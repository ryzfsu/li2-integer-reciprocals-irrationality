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
def q11EdgeS002G010082P08U : Rat := ((9197055590402070271 : Rat) / 8038669054133645000)
def q11EdgeS002G010082P08LogArgument : Rat := ((86208106627203955323108390282822013441 : Rat) / 64620200161885910767461520986025000000)
def q11EdgeS002G010082P08AtanArgument : Rat := ((9197055590402070271 : Rat) / 1273685634000000000)
theorem q11EdgeS002G010082P08U_exact : q11EdgeS002G010082X - pinnedEdge 8 = q11EdgeS002G010082P08U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 32 - (40 : Int) * 8038669054133645000) * (8038669054133645000 : Int) = (9197055590402070271 : Int) * 8038669054133645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G010082X - pinnedEdge 8) = N3.frac (9197055590402070271) (8038669054133645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082P08U = N3.frac (9197055590402070271) (8038669054133645000) := rfl
  have hInt9 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9197055590402070271 : Int) * 8038669054133645000 = (9197055590402070271 : Int) * 8038669054133645000 := rfl
  have hBridge12 : (q11EdgeS002G010082X - pinnedEdge 8) = q11EdgeS002G010082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082P08LogArgument_exact : q11EdgeS002G010082P08U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082P08LogArgument := by
  have hBridge1 : q11EdgeS002G010082P08U = N3.frac (9197055590402070271) (8038669054133645000) := rfl
  have hInt2 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9197055590402070271 : Int) * (9197055590402070271 : Int) * (64620200161885910767461520986025000000 : Int) = (84585831532945973367108390282822013441 : Int) * 8038669054133645000 * 8038669054133645000 := rfl
  have hBridge6 : (q11EdgeS002G010082P08U * q11EdgeS002G010082P08U) = N3.frac (84585831532945973367108390282822013441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08U ^ 2) = (q11EdgeS002G010082P08U * q11EdgeS002G010082P08U) := pow_two q11EdgeS002G010082P08U
  have hBridge8 : (q11EdgeS002G010082P08U ^ 2) = N3.frac (84585831532945973367108390282822013441) (64620200161885910767461520986025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((84585831532945973367108390282822013441 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 64620200161885910767461520986025000000) * (64620200161885910767461520986025000000 : Int) = (86208106627203955323108390282822013441 : Int) * 64620200161885910767461520986025000000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082P08U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (86208106627203955323108390282822013441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082P08LogArgument = N3.frac (86208106627203955323108390282822013441) (64620200161885910767461520986025000000) := rfl
  have hInt23 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86208106627203955323108390282822013441 : Int) * 64620200161885910767461520986025000000 = (86208106627203955323108390282822013441 : Int) * 64620200161885910767461520986025000000 := rfl
  have hBridge26 : ((q11EdgeS002G010082P08U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082P08AtanArgument_exact : q11EdgeS002G010082P08U / q11EdgeS002G010082Y = q11EdgeS002G010082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G010082P08U = N3.frac (9197055590402070271) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9197055590402070271 : Int) * 1607733810826729 * (1273685634000000000 : Int) = (9197055590402070271 : Int) * 8038669054133645000 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082P08U / q11EdgeS002G010082Y) = N3.frac (9197055590402070271) (1273685634000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082P08AtanArgument = N3.frac (9197055590402070271) (1273685634000000000) := rfl
  have hInt10 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9197055590402070271 : Int) * 1273685634000000000 = (9197055590402070271 : Int) * 1273685634000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082P08U / q11EdgeS002G010082Y) = q11EdgeS002G010082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082P08LogK : Int := 1
def q11EdgeS002G010082P08LogDown : Rat := ((733414748079 : Rat) / 1099511627776)
def q11EdgeS002G010082P08LogUp : Rat := ((45838421755 : Rat) / 68719476736)
def q11EdgeS002G010082P08LogY : Rat := ((-366096879697 : Rat) / 1832926375855)
theorem q11EdgeS002G010082P08LogK_exact : logRed q11EdgeS002G010082P08LogArgument = q11EdgeS002G010082P08LogK := by
  have hBridge1 : q11EdgeS002G010082P08LogArgument = N3.frac (86208106627203955323108390282822013441) (64620200161885910767461520986025000000) := rfl
  have hInt2 : (64620200161885910767461520986025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (21223152585635335456725916564395596161 : Int) * 86208106627203955323108390282822013441 + (-28313248743958611437815075208230599822 : Int) * 64620200161885910767461520986025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082P08LogArgument.num = (86208106627203955323108390282822013441 : Int) ∧ q11EdgeS002G010082P08LogArgument.den = (64620200161885910767461520986025000000 : Nat) := N3.canonical hInt2 (21223152585635335456725916564395596161) (-28313248743958611437815075208230599822) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 86208106627203955323108390282822013441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (86208106627203955323108390282822013441 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 86208106627203955323108390282822013441 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64620200161885910767461520986025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64620200161885910767461520986025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64620200161885910767461520986025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (129240400323771821534923041972050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86208106627203955323108390282822013441 : Int) * 1 * (129240400323771821534923041972050000000 : Int) = (86208106627203955323108390282822013441 : Int) * 64620200161885910767461520986025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082P08LogArgument / pow2z (1 : Int)) = N3.frac (86208106627203955323108390282822013441) (129240400323771821534923041972050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (129240400323771821534923041972050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129240400323771821534923041972049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (86208106627203955323108390282822013441 : Int) * 3 ≤ (4 : Int) * 129240400323771821534923041972050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258337281413475420170366997039733959677 rfl
  have hBridge42 : (q11EdgeS002G010082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (129240400323771821534923041972050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129240400323771821534923041972049999999 rfl
  have hInt45 : (2 : Int) * 129240400323771821534923041972050000000 ≤ (86208106627203955323108390282822013441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143519234068222899479086904366040323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 125 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G010082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 86208106627203955323108390282822013441 : Int) - (Nat.log2 64620200161885910767461520986025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G010082P08LogDown_exact : rdn (q11EdgeS002G010082P08LogArgument / pow2z q11EdgeS002G010082P08LogK) = q11EdgeS002G010082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G010082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P08LogArgument = N3.frac (86208106627203955323108390282822013441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129240400323771821534923041972050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86208106627203955323108390282822013441 : Int) * 1 * (129240400323771821534923041972050000000 : Int) = (86208106627203955323108390282822013441 : Int) * 64620200161885910767461520986025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P08LogArgument / pow2z q11EdgeS002G010082P08LogK) = N3.frac (86208106627203955323108390282822013441) (129240400323771821534923041972050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (129240400323771821534923041972050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733414748079 : Int) * 129240400323771821534923041972050000000 ≤ (86208106627203955323108390282822013441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75773594741956299365338900207710937216 rfl
  have hInt18 : (86208106627203955323108390282822013441 : Int) * 1099511627776 < ((733414748079 : Int)+1) * 129240400323771821534923041972050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53466805581815522169584141764339062783 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082P08LogArgument / pow2z q11EdgeS002G010082P08LogK)) = N3.frac (733414748079) 1099511627776 := root129_rdn_cert (733414748079 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P08LogDown = N3.frac (733414748079) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733414748079 : Int) * 1099511627776 = (733414748079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082P08LogArgument / pow2z q11EdgeS002G010082P08LogK)) = q11EdgeS002G010082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P08LogUp_exact : rup (q11EdgeS002G010082P08LogArgument / pow2z q11EdgeS002G010082P08LogK) = q11EdgeS002G010082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G010082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P08LogArgument = N3.frac (86208106627203955323108390282822013441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129240400323771821534923041972050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86208106627203955323108390282822013441 : Int) * 1 * (129240400323771821534923041972050000000 : Int) = (86208106627203955323108390282822013441 : Int) * 64620200161885910767461520986025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P08LogArgument / pow2z q11EdgeS002G010082P08LogK) = N3.frac (86208106627203955323108390282822013441) (129240400323771821534923041972050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (129240400323771821534923041972050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733414748080 : Int)-1) * 129240400323771821534923041972050000000 < (86208106627203955323108390282822013441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75773594741956299365338900207710937215 rfl
  have hInt18 : (86208106627203955323108390282822013441 : Int) * 1099511627776 ≤ (733414748080 : Int) * 129240400323771821534923041972050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53466805581815522169584141764339062784 rfl
  have hBridge19 : (rup (q11EdgeS002G010082P08LogArgument / pow2z q11EdgeS002G010082P08LogK)) = N3.frac (733414748080) 1099511627776 := root129_rup_cert (733414748080 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P08LogUp = N3.frac (45838421755) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733414748080 : Int) * 68719476736 = (45838421755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082P08LogArgument / pow2z q11EdgeS002G010082P08LogK)) = q11EdgeS002G010082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P08LogY_exact : logCoordinate q11EdgeS002G010082P08LogDown = q11EdgeS002G010082P08LogY := by
  have hBridge1 : q11EdgeS002G010082P08LogDown = N3.frac (733414748079) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733414748079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-366096879697 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082P08LogDown - (1 : Rat)) = N3.frac (-366096879697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733414748079 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1832926375855 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082P08LogDown + (1 : Rat)) = N3.frac (1832926375855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-366096879697 : Int) * 1099511627776 * (1832926375855 : Int) = (-366096879697 : Int) * 1099511627776 * (1832926375855 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082P08LogDown - (1 : Rat)) / (q11EdgeS002G010082P08LogDown + (1 : Rat))) = N3.frac (-366096879697) (1832926375855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082P08LogDown = ((q11EdgeS002G010082P08LogDown - (1 : Rat)) / (q11EdgeS002G010082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082P08LogDown = N3.frac (-366096879697) (1832926375855) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt23 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-366096879697 : Int) * 1832926375855 = (-366096879697 : Int) * 1832926375855 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082P08LogDown = q11EdgeS002G010082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082P08LogH0 : Rat := ((300649831584891862174390233854828569677139858374228365432313240885160394483078011211533593851059224790857976648425692176694012 : Rat) / 296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125)
def q11EdgeS002G010082P08LogH1 : Rat := ((30153897768094081023037437738248653699021000116537334587043312045896106478258462380505606055700495943 : Rat) / 88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125)
def q11EdgeS002G010082P08LogH2 : Rat := ((5410296292785856183078531646210310250456921673896620206800900550537196227552 : Rat) / 26278668671370379773829956193574816728600183192538741999066703846746922703125)
def q11EdgeS002G010082P08LogH3 : Rat := ((1153220206598604156302578726033966079760235034883503 : Rat) / 7821919061243295664819484951580591940491222065083125)
def q11EdgeS002G010082P08LogH4 : Rat := ((38162052420269309214097556 : Rat) / 332602290831189527971121475)
def q11EdgeS002G010082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P08LogP1 : Rat := ((134026925323879690811809 : Rat) / 3359619099304944726981025)
def q11EdgeS002G010082P08LogP2 : Rat := ((17963216711772823163813082035002995177453852481 : Rat) / 11287040492414568058902575687706481876610710050625)
def q11EdgeS002G010082P08LogP3 : Rat := ((2407554704805443861809140972212377836657242718331046167865645418748129 : Rat) / 37920156812944270957907584694913155452525516872350277054930308581164390625)
def q11EdgeS002G010082P08LogP4 : Rat := ((322677154634114437463307347025685441643182991926727896978762372764770537736230950348509855361 : Rat) / 127397283077406094999218292415937864569254088327787713890146414225480718849638176710934390062890625)
def q11EdgeS002G010082P08LogP5 : Rat := ((43247426907868435226243149708266693052754260578721036077192186608244484696533923119977841682622270412738955260758049 : Rat) / 428006345426412141844546123332030608545715618791310315581432995738455349908446333761030350196924915987596589420041025390625)
def q11EdgeS002G010082P08LogP6 : Rat := ((5796319656630827933261786410224109674497748430784180281118904692439954977975686839932534160449452605080754008213942078742709606405541000641 : Rat) / 1437938292718283808938637773712503774549672949102281267057896822562399020227241943305469518418642873017300062773180089331848539079173930527587890625)
theorem q11EdgeS002G010082P08LogH6_exact : hsum (q11EdgeS002G010082P08LogY ^ 2) 6 0 = q11EdgeS002G010082P08LogH6 := by
  have hBridge1 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt2 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge6 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge8 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082P08LogH5_exact : hsum (q11EdgeS002G010082P08LogY ^ 2) 5 1 = q11EdgeS002G010082P08LogH5 := by
  have hBridge1 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt2 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge6 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge8 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134026925323879690811809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3359619099304944726981025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH6)) = q11EdgeS002G010082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P08LogY ^ 2) 5 0 q11EdgeS002G010082P08LogH6 q11EdgeS002G010082P08LogH5 q11EdgeS002G010082P08LogH6_exact hBridge32
theorem q11EdgeS002G010082P08LogH4_exact : hsum (q11EdgeS002G010082P08LogY ^ 2) 4 2 = q11EdgeS002G010082P08LogH4 := by
  have hBridge1 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt2 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge6 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge8 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P08LogH4 = N3.frac (38162052420269309214097556) (332602290831189527971121475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36955810092354391996791275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134026925323879690811809 : Int) * (1 : Int) * (36955810092354391996791275 : Int) = (134026925323879690811809 : Int) * 3359619099304944726981025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH5) = N3.frac (134026925323879690811809) (36955810092354391996791275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36955810092354391996791275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332602290831189527971121475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36955810092354391996791275 + (134026925323879690811809 : Int) * 9) * (332602290831189527971121475 : Int) = (38162052420269309214097556 : Int) * 9 * 36955810092354391996791275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH5)) = N3.frac (38162052420269309214097556) (332602290831189527971121475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332602290831189527971121475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332602290831189527971121475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38162052420269309214097556 : Int) * 332602290831189527971121475 = (38162052420269309214097556 : Int) * 332602290831189527971121475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH5)) = q11EdgeS002G010082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P08LogY ^ 2) 4 1 q11EdgeS002G010082P08LogH5 q11EdgeS002G010082P08LogH4 q11EdgeS002G010082P08LogH5_exact hBridge32
theorem q11EdgeS002G010082P08LogH3_exact : hsum (q11EdgeS002G010082P08LogY ^ 2) 3 3 = q11EdgeS002G010082P08LogH3 := by
  have hBridge1 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt2 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge6 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge8 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P08LogH3 = N3.frac (1153220206598604156302578726033966079760235034883503) (7821919061243295664819484951580591940491222065083125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P08LogH4 = N3.frac (38162052420269309214097556) (332602290831189527971121475) := rfl
  have hInt19 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332602290831189527971121475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1117417008749042237831354993082941705784460295011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134026925323879690811809 : Int) * (38162052420269309214097556 : Int) * (1117417008749042237831354993082941705784460295011875 : Int) = (5114742549937416924460533278717767710824962838804 : Int) * 3359619099304944726981025 * 332602290831189527971121475 := rfl
  have hBridge23 : ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH4) = N3.frac (5114742549937416924460533278717767710824962838804) (1117417008749042237831354993082941705784460295011875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1117417008749042237831354993082941705784460295011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7821919061243295664819484951580591940491222065083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1117417008749042237831354993082941705784460295011875 + (5114742549937416924460533278717767710824962838804 : Int) * 7) * (7821919061243295664819484951580591940491222065083125 : Int) = (1153220206598604156302578726033966079760235034883503 : Int) * 7 * 1117417008749042237831354993082941705784460295011875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH4)) = N3.frac (1153220206598604156302578726033966079760235034883503) (7821919061243295664819484951580591940491222065083125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7821919061243295664819484951580591940491222065083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7821919061243295664819484951580591940491222065083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1153220206598604156302578726033966079760235034883503 : Int) * 7821919061243295664819484951580591940491222065083125 = (1153220206598604156302578726033966079760235034883503 : Int) * 7821919061243295664819484951580591940491222065083125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH4)) = q11EdgeS002G010082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P08LogY ^ 2) 3 2 q11EdgeS002G010082P08LogH4 q11EdgeS002G010082P08LogH3 q11EdgeS002G010082P08LogH4_exact hBridge32
theorem q11EdgeS002G010082P08LogH2_exact : hsum (q11EdgeS002G010082P08LogY ^ 2) 2 4 = q11EdgeS002G010082P08LogH2 := by
  have hBridge1 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt2 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge6 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge8 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P08LogH2 = N3.frac (5410296292785856183078531646210310250456921673896620206800900550537196227552) (26278668671370379773829956193574816728600183192538741999066703846746922703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P08LogH3 = N3.frac (1153220206598604156302578726033966079760235034883503) (7821919061243295664819484951580591940491222065083125) := rfl
  have hInt19 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7821919061243295664819484951580591940491222065083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26278668671370379773829956193574816728600183192538741999066703846746922703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134026925323879690811809 : Int) * (1153220206598604156302578726033966079760235034883503 : Int) * (26278668671370379773829956193574816728600183192538741999066703846746922703125 : Int) = (154562558511780228312540407495346904736885035388871806987559781187811686927 : Int) * 3359619099304944726981025 * 7821919061243295664819484951580591940491222065083125 := rfl
  have hBridge23 : ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH3) = N3.frac (154562558511780228312540407495346904736885035388871806987559781187811686927) (26278668671370379773829956193574816728600183192538741999066703846746922703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26278668671370379773829956193574816728600183192538741999066703846746922703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26278668671370379773829956193574816728600183192538741999066703846746922703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26278668671370379773829956193574816728600183192538741999066703846746922703125 + (154562558511780228312540407495346904736885035388871806987559781187811686927 : Int) * 5) * (26278668671370379773829956193574816728600183192538741999066703846746922703125 : Int) = (5410296292785856183078531646210310250456921673896620206800900550537196227552 : Int) * 5 * 26278668671370379773829956193574816728600183192538741999066703846746922703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH3)) = N3.frac (5410296292785856183078531646210310250456921673896620206800900550537196227552) (26278668671370379773829956193574816728600183192538741999066703846746922703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26278668671370379773829956193574816728600183192538741999066703846746922703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26278668671370379773829956193574816728600183192538741999066703846746922703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5410296292785856183078531646210310250456921673896620206800900550537196227552 : Int) * 26278668671370379773829956193574816728600183192538741999066703846746922703125 = (5410296292785856183078531646210310250456921673896620206800900550537196227552 : Int) * 26278668671370379773829956193574816728600183192538741999066703846746922703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH3)) = q11EdgeS002G010082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P08LogY ^ 2) 2 3 q11EdgeS002G010082P08LogH3 q11EdgeS002G010082P08LogH2 q11EdgeS002G010082P08LogH3_exact hBridge32
theorem q11EdgeS002G010082P08LogH1_exact : hsum (q11EdgeS002G010082P08LogY ^ 2) 1 5 = q11EdgeS002G010082P08LogH1 := by
  have hBridge1 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt2 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge6 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge8 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P08LogH1 = N3.frac (30153897768094081023037437738248653699021000116537334587043312045896106478258462380505606055700495943) (88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P08LogH2 = N3.frac (5410296292785856183078531646210310250456921673896620206800900550537196227552) (26278668671370379773829956193574816728600183192538741999066703846746922703125) := rfl
  have hInt19 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26278668671370379773829956193574816728600183192538741999066703846746922703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134026925323879690811809 : Int) * (5410296292785856183078531646210310250456921673896620206800900550537196227552 : Int) * (88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 : Int) = (725125377213273078218012190167006983523305712818372678419490359810060423992043560279761951172761568 : Int) * 3359619099304944726981025 * 26278668671370379773829956193574816728600183192538741999066703846746922703125 := rfl
  have hBridge23 : ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH2) = N3.frac (725125377213273078218012190167006983523305712818372678419490359810060423992043560279761951172761568) (88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 + (725125377213273078218012190167006983523305712818372678419490359810060423992043560279761951172761568 : Int) * 3) * (88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 : Int) = (30153897768094081023037437738248653699021000116537334587043312045896106478258462380505606055700495943 : Int) * 3 * 88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH2)) = N3.frac (30153897768094081023037437738248653699021000116537334587043312045896106478258462380505606055700495943) (88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30153897768094081023037437738248653699021000116537334587043312045896106478258462380505606055700495943 : Int) * 88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 = (30153897768094081023037437738248653699021000116537334587043312045896106478258462380505606055700495943 : Int) * 88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH2)) = q11EdgeS002G010082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P08LogY ^ 2) 1 4 q11EdgeS002G010082P08LogH2 q11EdgeS002G010082P08LogH1 q11EdgeS002G010082P08LogH2_exact hBridge32
theorem q11EdgeS002G010082P08LogH0_exact : hsum (q11EdgeS002G010082P08LogY ^ 2) 0 6 = q11EdgeS002G010082P08LogH0 := by
  have hBridge1 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt2 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge6 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge8 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P08LogH0 = N3.frac (300649831584891862174390233854828569677139858374228365432313240885160394483078011211533593851059224790857976648425692176694012) (296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P08LogH1 = N3.frac (30153897768094081023037437738248653699021000116537334587043312045896106478258462380505606055700495943) (88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125) := rfl
  have hInt19 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134026925323879690811809 : Int) * (30153897768094081023037437738248653699021000116537334587043312045896106478258462380505606055700495943 : Int) * (296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 : Int) = (4041434204388247876119770385731357954958934551850316734380174838410836996524701915139561164590258011453540180337261580990887 : Int) * 3359619099304944726981025 * 88286317172642423834458276644244940146493083211156885725871465058258138162799256460677532313583203125 := rfl
  have hBridge23 : ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH1) = N3.frac (4041434204388247876119770385731357954958934551850316734380174838410836996524701915139561164590258011453540180337261580990887) (296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 + (4041434204388247876119770385731357954958934551850316734380174838410836996524701915139561164590258011453540180337261580990887 : Int) * 1) * (296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 : Int) = (300649831584891862174390233854828569677139858374228365432313240885160394483078011211533593851059224790857976648425692176694012 : Int) * 1 * 296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH1)) = N3.frac (300649831584891862174390233854828569677139858374228365432313240885160394483078011211533593851059224790857976648425692176694012) (296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (300649831584891862174390233854828569677139858374228365432313240885160394483078011211533593851059224790857976648425692176694012 : Int) * 296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 = (300649831584891862174390233854828569677139858374228365432313240885160394483078011211533593851059224790857976648425692176694012 : Int) * 296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P08LogY ^ 2) * q11EdgeS002G010082P08LogH1)) = q11EdgeS002G010082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P08LogY ^ 2) 0 5 q11EdgeS002G010082P08LogH1 q11EdgeS002G010082P08LogH0 q11EdgeS002G010082P08LogH1_exact hBridge32
theorem q11EdgeS002G010082P08LogP0_exact : (q11EdgeS002G010082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P08LogP0 := by
  have hBridge1 : q11EdgeS002G010082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082P08LogP1_exact : (q11EdgeS002G010082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P08LogP1 := by
  have hBridge1 : q11EdgeS002G010082P08LogP1 = N3.frac (134026925323879690811809) (3359619099304944726981025) := rfl
  have hBridge2 : q11EdgeS002G010082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt4 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge8 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge10 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134026925323879690811809 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1 * 3359619099304944726981025 := rfl
  have hBridge15 : (q11EdgeS002G010082P08LogP0 * (q11EdgeS002G010082P08LogY ^ 2)) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134026925323879690811809 : Int) * 3359619099304944726981025 = (134026925323879690811809 : Int) * 3359619099304944726981025 := rfl
  have hBridge19 : (q11EdgeS002G010082P08LogP0 * (q11EdgeS002G010082P08LogY ^ 2)) = q11EdgeS002G010082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P08LogY ^ 2) 0 q11EdgeS002G010082P08LogP0 q11EdgeS002G010082P08LogP1 q11EdgeS002G010082P08LogP0_exact hBridge19
theorem q11EdgeS002G010082P08LogP2_exact : (q11EdgeS002G010082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P08LogP2 := by
  have hBridge1 : q11EdgeS002G010082P08LogP2 = N3.frac (17963216711772823163813082035002995177453852481) (11287040492414568058902575687706481876610710050625) := rfl
  have hBridge2 : q11EdgeS002G010082P08LogP1 = N3.frac (134026925323879690811809) (3359619099304944726981025) := rfl
  have hBridge3 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt4 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge8 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge10 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge9.trans hBridge8
  have hInt11 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11287040492414568058902575687706481876610710050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134026925323879690811809 : Int) * (134026925323879690811809 : Int) * (11287040492414568058902575687706481876610710050625 : Int) = (17963216711772823163813082035002995177453852481 : Int) * 3359619099304944726981025 * 3359619099304944726981025 := rfl
  have hBridge15 : (q11EdgeS002G010082P08LogP1 * (q11EdgeS002G010082P08LogY ^ 2)) = N3.frac (17963216711772823163813082035002995177453852481) (11287040492414568058902575687706481876610710050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11287040492414568058902575687706481876610710050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11287040492414568058902575687706481876610710050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17963216711772823163813082035002995177453852481 : Int) * 11287040492414568058902575687706481876610710050625 = (17963216711772823163813082035002995177453852481 : Int) * 11287040492414568058902575687706481876610710050625 := rfl
  have hBridge19 : (q11EdgeS002G010082P08LogP1 * (q11EdgeS002G010082P08LogY ^ 2)) = q11EdgeS002G010082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P08LogY ^ 2) 1 q11EdgeS002G010082P08LogP1 q11EdgeS002G010082P08LogP2 q11EdgeS002G010082P08LogP1_exact hBridge19
theorem q11EdgeS002G010082P08LogP3_exact : (q11EdgeS002G010082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P08LogP3 := by
  have hBridge1 : q11EdgeS002G010082P08LogP3 = N3.frac (2407554704805443861809140972212377836657242718331046167865645418748129) (37920156812944270957907584694913155452525516872350277054930308581164390625) := rfl
  have hBridge2 : q11EdgeS002G010082P08LogP2 = N3.frac (17963216711772823163813082035002995177453852481) (11287040492414568058902575687706481876610710050625) := rfl
  have hBridge3 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt4 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge8 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge10 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge9.trans hBridge8
  have hInt11 : (11287040492414568058902575687706481876610710050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37920156812944270957907584694913155452525516872350277054930308581164390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17963216711772823163813082035002995177453852481 : Int) * (134026925323879690811809 : Int) * (37920156812944270957907584694913155452525516872350277054930308581164390625 : Int) = (2407554704805443861809140972212377836657242718331046167865645418748129 : Int) * 11287040492414568058902575687706481876610710050625 * 3359619099304944726981025 := rfl
  have hBridge15 : (q11EdgeS002G010082P08LogP2 * (q11EdgeS002G010082P08LogY ^ 2)) = N3.frac (2407554704805443861809140972212377836657242718331046167865645418748129) (37920156812944270957907584694913155452525516872350277054930308581164390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37920156812944270957907584694913155452525516872350277054930308581164390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37920156812944270957907584694913155452525516872350277054930308581164390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2407554704805443861809140972212377836657242718331046167865645418748129 : Int) * 37920156812944270957907584694913155452525516872350277054930308581164390625 = (2407554704805443861809140972212377836657242718331046167865645418748129 : Int) * 37920156812944270957907584694913155452525516872350277054930308581164390625 := rfl
  have hBridge19 : (q11EdgeS002G010082P08LogP2 * (q11EdgeS002G010082P08LogY ^ 2)) = q11EdgeS002G010082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P08LogY ^ 2) 2 q11EdgeS002G010082P08LogP2 q11EdgeS002G010082P08LogP3 q11EdgeS002G010082P08LogP2_exact hBridge19
theorem q11EdgeS002G010082P08LogP4_exact : (q11EdgeS002G010082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P08LogP4 := by
  have hBridge1 : q11EdgeS002G010082P08LogP4 = N3.frac (322677154634114437463307347025685441643182991926727896978762372764770537736230950348509855361) (127397283077406094999218292415937864569254088327787713890146414225480718849638176710934390062890625) := rfl
  have hBridge2 : q11EdgeS002G010082P08LogP3 = N3.frac (2407554704805443861809140972212377836657242718331046167865645418748129) (37920156812944270957907584694913155452525516872350277054930308581164390625) := rfl
  have hBridge3 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt4 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge8 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge10 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge9.trans hBridge8
  have hInt11 : (37920156812944270957907584694913155452525516872350277054930308581164390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127397283077406094999218292415937864569254088327787713890146414225480718849638176710934390062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2407554704805443861809140972212377836657242718331046167865645418748129 : Int) * (134026925323879690811809 : Int) * (127397283077406094999218292415937864569254088327787713890146414225480718849638176710934390062890625 : Int) = (322677154634114437463307347025685441643182991926727896978762372764770537736230950348509855361 : Int) * 37920156812944270957907584694913155452525516872350277054930308581164390625 * 3359619099304944726981025 := rfl
  have hBridge15 : (q11EdgeS002G010082P08LogP3 * (q11EdgeS002G010082P08LogY ^ 2)) = N3.frac (322677154634114437463307347025685441643182991926727896978762372764770537736230950348509855361) (127397283077406094999218292415937864569254088327787713890146414225480718849638176710934390062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127397283077406094999218292415937864569254088327787713890146414225480718849638176710934390062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127397283077406094999218292415937864569254088327787713890146414225480718849638176710934390062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (322677154634114437463307347025685441643182991926727896978762372764770537736230950348509855361 : Int) * 127397283077406094999218292415937864569254088327787713890146414225480718849638176710934390062890625 = (322677154634114437463307347025685441643182991926727896978762372764770537736230950348509855361 : Int) * 127397283077406094999218292415937864569254088327787713890146414225480718849638176710934390062890625 := rfl
  have hBridge19 : (q11EdgeS002G010082P08LogP3 * (q11EdgeS002G010082P08LogY ^ 2)) = q11EdgeS002G010082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P08LogY ^ 2) 3 q11EdgeS002G010082P08LogP3 q11EdgeS002G010082P08LogP4 q11EdgeS002G010082P08LogP3_exact hBridge19
theorem q11EdgeS002G010082P08LogP5_exact : (q11EdgeS002G010082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P08LogP5 := by
  have hBridge1 : q11EdgeS002G010082P08LogP5 = N3.frac (43247426907868435226243149708266693052754260578721036077192186608244484696533923119977841682622270412738955260758049) (428006345426412141844546123332030608545715618791310315581432995738455349908446333761030350196924915987596589420041025390625) := rfl
  have hBridge2 : q11EdgeS002G010082P08LogP4 = N3.frac (322677154634114437463307347025685441643182991926727896978762372764770537736230950348509855361) (127397283077406094999218292415937864569254088327787713890146414225480718849638176710934390062890625) := rfl
  have hBridge3 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt4 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge8 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge10 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge9.trans hBridge8
  have hInt11 : (127397283077406094999218292415937864569254088327787713890146414225480718849638176710934390062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (428006345426412141844546123332030608545715618791310315581432995738455349908446333761030350196924915987596589420041025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (322677154634114437463307347025685441643182991926727896978762372764770537736230950348509855361 : Int) * (134026925323879690811809 : Int) * (428006345426412141844546123332030608545715618791310315581432995738455349908446333761030350196924915987596589420041025390625 : Int) = (43247426907868435226243149708266693052754260578721036077192186608244484696533923119977841682622270412738955260758049 : Int) * 127397283077406094999218292415937864569254088327787713890146414225480718849638176710934390062890625 * 3359619099304944726981025 := rfl
  have hBridge15 : (q11EdgeS002G010082P08LogP4 * (q11EdgeS002G010082P08LogY ^ 2)) = N3.frac (43247426907868435226243149708266693052754260578721036077192186608244484696533923119977841682622270412738955260758049) (428006345426412141844546123332030608545715618791310315581432995738455349908446333761030350196924915987596589420041025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (428006345426412141844546123332030608545715618791310315581432995738455349908446333761030350196924915987596589420041025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (428006345426412141844546123332030608545715618791310315581432995738455349908446333761030350196924915987596589420041025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43247426907868435226243149708266693052754260578721036077192186608244484696533923119977841682622270412738955260758049 : Int) * 428006345426412141844546123332030608545715618791310315581432995738455349908446333761030350196924915987596589420041025390625 = (43247426907868435226243149708266693052754260578721036077192186608244484696533923119977841682622270412738955260758049 : Int) * 428006345426412141844546123332030608545715618791310315581432995738455349908446333761030350196924915987596589420041025390625 := rfl
  have hBridge19 : (q11EdgeS002G010082P08LogP4 * (q11EdgeS002G010082P08LogY ^ 2)) = q11EdgeS002G010082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P08LogY ^ 2) 4 q11EdgeS002G010082P08LogP4 q11EdgeS002G010082P08LogP5 q11EdgeS002G010082P08LogP4_exact hBridge19
theorem q11EdgeS002G010082P08LogP6_exact : (q11EdgeS002G010082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P08LogP6 := by
  have hBridge1 : q11EdgeS002G010082P08LogP6 = N3.frac (5796319656630827933261786410224109674497748430784180281118904692439954977975686839932534160449452605080754008213942078742709606405541000641) (1437938292718283808938637773712503774549672949102281267057896822562399020227241943305469518418642873017300062773180089331848539079173930527587890625) := rfl
  have hBridge2 : q11EdgeS002G010082P08LogP5 = N3.frac (43247426907868435226243149708266693052754260578721036077192186608244484696533923119977841682622270412738955260758049) (428006345426412141844546123332030608545715618791310315581432995738455349908446333761030350196924915987596589420041025390625) := rfl
  have hBridge3 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hInt4 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge8 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge10 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge9.trans hBridge8
  have hInt11 : (428006345426412141844546123332030608545715618791310315581432995738455349908446333761030350196924915987596589420041025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1437938292718283808938637773712503774549672949102281267057896822562399020227241943305469518418642873017300062773180089331848539079173930527587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43247426907868435226243149708266693052754260578721036077192186608244484696533923119977841682622270412738955260758049 : Int) * (134026925323879690811809 : Int) * (1437938292718283808938637773712503774549672949102281267057896822562399020227241943305469518418642873017300062773180089331848539079173930527587890625 : Int) = (5796319656630827933261786410224109674497748430784180281118904692439954977975686839932534160449452605080754008213942078742709606405541000641 : Int) * 428006345426412141844546123332030608545715618791310315581432995738455349908446333761030350196924915987596589420041025390625 * 3359619099304944726981025 := rfl
  have hBridge15 : (q11EdgeS002G010082P08LogP5 * (q11EdgeS002G010082P08LogY ^ 2)) = N3.frac (5796319656630827933261786410224109674497748430784180281118904692439954977975686839932534160449452605080754008213942078742709606405541000641) (1437938292718283808938637773712503774549672949102281267057896822562399020227241943305469518418642873017300062773180089331848539079173930527587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1437938292718283808938637773712503774549672949102281267057896822562399020227241943305469518418642873017300062773180089331848539079173930527587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1437938292718283808938637773712503774549672949102281267057896822562399020227241943305469518418642873017300062773180089331848539079173930527587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5796319656630827933261786410224109674497748430784180281118904692439954977975686839932534160449452605080754008213942078742709606405541000641 : Int) * 1437938292718283808938637773712503774549672949102281267057896822562399020227241943305469518418642873017300062773180089331848539079173930527587890625 = (5796319656630827933261786410224109674497748430784180281118904692439954977975686839932534160449452605080754008213942078742709606405541000641 : Int) * 1437938292718283808938637773712503774549672949102281267057896822562399020227241943305469518418642873017300062773180089331848539079173930527587890625 := rfl
  have hBridge19 : (q11EdgeS002G010082P08LogP5 * (q11EdgeS002G010082P08LogY ^ 2)) = q11EdgeS002G010082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P08LogY ^ 2) 5 q11EdgeS002G010082P08LogP5 q11EdgeS002G010082P08LogP6 q11EdgeS002G010082P08LogP5_exact hBridge19
def q11EdgeS002G010082P08LogPositive : QI := ⟨((316920106979 : Rat) / 1099511627776), ((158460055335 : Rat) / 549755813888)⟩
theorem q11EdgeS002G010082P08LogPositive_exact : logPos q11EdgeS002G010082P08LogArgument q11EdgeS002G010082P08LogK = q11EdgeS002G010082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082P08LogArgument q11EdgeS002G010082P08LogK q11EdgeS002G010082P08LogDown q11EdgeS002G010082P08LogUp q11EdgeS002G010082P08LogY q11EdgeS002G010082P08LogH0 q11EdgeS002G010082P08LogP6 q11EdgeS002G010082P08LogPositive
    q11EdgeS002G010082P08LogDown_exact q11EdgeS002G010082P08LogUp_exact q11EdgeS002G010082P08LogY_exact q11EdgeS002G010082P08LogH0_exact q11EdgeS002G010082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P08LogDown = N3.frac (733414748079) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082P08LogUp = N3.frac (45838421755) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G010082P08LogY = N3.frac (-366096879697) (1832926375855) := rfl
  have hBridge7 : q11EdgeS002G010082P08LogH0 = N3.frac (300649831584891862174390233854828569677139858374228365432313240885160394483078011211533593851059224790857976648425692176694012) (296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125) := rfl
  have hBridge8 : q11EdgeS002G010082P08LogP6 = N3.frac (5796319656630827933261786410224109674497748430784180281118904692439954977975686839932534160449452605080754008213942078742709606405541000641) (1437938292718283808938637773712503774549672949102281267057896822562399020227241943305469518418642873017300062773180089331848539079173930527587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733414748079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733414748078 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1832926375855 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1832926375854 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-366096879697 : Int) * 1 < (0 : Int) * 1832926375855 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366096879696 rfl
  have hBridge16 : q11EdgeS002G010082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G010082P08LogY) = N3.frac (366096879697) (1832926375855) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-366096879697) (1832926375855))
  have hInt18 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-366096879697 : Int) * (300649831584891862174390233854828569677139858374228365432313240885160394483078011211533593851059224790857976648425692176694012 : Int) * (543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875 : Int) = (-110066965224657466909212046277882871435650452862273499904878533944754746731620473172774831326965287954280812662471535893255101778344274364 : Int) * 1832926375855 * 296608397380503614298270463469097211722180923822378048697933066046749557486553309296394032686468966779404436468088430595703125 := rfl
  have hBridge22 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogH0) = N3.frac (-110066965224657466909212046277882871435650452862273499904878533944754746731620473172774831326965287954280812662471535893255101778344274364) (543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-110066965224657466909212046277882871435650452862273499904878533944754746731620473172774831326965287954280812662471535893255101778344274364 : Int) * (543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875 : Int) = (-220133930449314933818424092555765742871300905724546999809757067889509493463240946345549662653930575908561625324943071786510203556688548728 : Int) * 1 * 543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogH0)) = N3.frac (-220133930449314933818424092555765742871300905724546999809757067889509493463240946345549662653930575908561625324943071786510203556688548728) (543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1437938292718283808938637773712503774549672949102281267057896822562399020227241943305469518418642873017300062773180089331848539079173930527587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2635635023575250078413222588651465132183340023273574278541288221437818030739521413685141623594255251907124772775908982032270291162166611389127220458265380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (366096879697 : Int) * (5796319656630827933261786410224109674497748430784180281118904692439954977975686839932534160449452605080754008213942078742709606405541000641 : Int) * (2635635023575250078413222588651465132183340023273574278541288221437818030739521413685141623594255251907124772775908982032270291162166611389127220458265380859375 : Int) = (2122014540018932562224847364231125370313536036162166579747547291740598982968061309629727054134406145811752051115150103039595859792055564305869176885777 : Int) * 1832926375855 * 1437938292718283808938637773712503774549672949102281267057896822562399020227241943305469518418642873017300062773180089331848539079173930527587890625 := rfl
  have hBridge32 : ((-q11EdgeS002G010082P08LogY) * q11EdgeS002G010082P08LogP6) = N3.frac (2122014540018932562224847364231125370313536036162166579747547291740598982968061309629727054134406145811752051115150103039595859792055564305869176885777) (2635635023575250078413222588651465132183340023273574278541288221437818030739521413685141623594255251907124772775908982032270291162166611389127220458265380859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1832926375855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-366096879697 : Int) * (-366096879697 : Int) * (3359619099304944726981025 : Int) = (134026925323879690811809 : Int) * 1832926375855 * 1832926375855 := rfl
  have hBridge37 : (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) = N3.frac (134026925323879690811809) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G010082P08LogY ^ 2) = (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogY) := pow_two q11EdgeS002G010082P08LogY
  have hBridge39 : (q11EdgeS002G010082P08LogY ^ 2) = N3.frac (134026925323879690811809) (3359619099304944726981025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3359619099304944726981025 - (134026925323879690811809 : Int) * 1) * (3359619099304944726981025 : Int) = (3225592173981065036169216 : Int) * 1 * 3359619099304944726981025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G010082P08LogY ^ 2)) = N3.frac (3225592173981065036169216) (3359619099304944726981025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2635635023575250078413222588651465132183340023273574278541288221437818030739521413685141623594255251907124772775908982032270291162166611389127220458265380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3359619099304944726981025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2530490348525985329481738617284903062139289389051592003056214826298930416373221463113405541799656538310654457757234682267957121590999182162875593523200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3225592173981065036169216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2122014540018932562224847364231125370313536036162166579747547291740598982968061309629727054134406145811752051115150103039595859792055564305869176885777 : Int) * 3359619099304944726981025 * (2530490348525985329481738617284903062139289389051592003056214826298930416373221463113405541799656538310654457757234682267957121590999182162875593523200000000000 : Int) = (2122014540018932562224847364231125370313536036162166579747547291740598982968061309629727054134406145811752051115150103039595859792055564305869176885777 : Int) * 2635635023575250078413222588651465132183340023273574278541288221437818030739521413685141623594255251907124772775908982032270291162166611389127220458265380859375 * (3225592173981065036169216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G010082P08LogY) * q11EdgeS002G010082P08LogP6) / ((1 : Rat) - (q11EdgeS002G010082P08LogY ^ 2))) = N3.frac (2122014540018932562224847364231125370313536036162166579747547291740598982968061309629727054134406145811752051115150103039595859792055564305869176885777) (2530490348525985329481738617284903062139289389051592003056214826298930416373221463113405541799656538310654457757234682267957121590999182162875593523200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2530490348525985329481738617284903062139289389051592003056214826298930416373221463113405541799656538310654457757234682267957121590999182162875593523200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1265245174262992664740869308642451531069644694525796001528107413149465208186610731556702770899828269155327228878617341133978560795499591081437796761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2122014540018932562224847364231125370313536036162166579747547291740598982968061309629727054134406145811752051115150103039595859792055564305869176885777 : Int) * (1265245174262992664740869308642451531069644694525796001528107413149465208186610731556702770899828269155327228878617341133978560795499591081437796761600000000000 : Int) = (2122014540018932562224847364231125370313536036162166579747547291740598982968061309629727054134406145811752051115150103039595859792055564305869176885777 : Int) * 1 * 2530490348525985329481738617284903062139289389051592003056214826298930416373221463113405541799656538310654457757234682267957121590999182162875593523200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G010082P08LogY) * q11EdgeS002G010082P08LogP6) / ((1 : Rat) - (q11EdgeS002G010082P08LogY ^ 2)))) = N3.frac (2122014540018932562224847364231125370313536036162166579747547291740598982968061309629727054134406145811752051115150103039595859792055564305869176885777) (1265245174262992664740869308642451531069644694525796001528107413149465208186610731556702770899828269155327228878617341133978560795499591081437796761600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G010082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G010082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G010082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G010082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((45838421755 : Int) * 1099511627776 - (733414748079 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G010082P08LogUp - q11EdgeS002G010082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733414748079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733414748079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733414748079 : Int) = (1 : Int) * 1099511627776 * (733414748079 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G010082P08LogUp - q11EdgeS002G010082P08LogDown) / q11EdgeS002G010082P08LogDown) = N3.frac (1) (733414748079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1265245174262992664740869308642451531069644694525796001528107413149465208186610731556702770899828269155327228878617341133978560795499591081437796761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (58454327050950261111028162059281260735417584887091775270598562487505292618221415797919668015572066034976117974192121160389809508752081107962426210385920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-220133930449314933818424092555765742871300905724546999809757067889509493463240946345549662653930575908561625324943071786510203556688548728 : Int) * 1265245174262992664740869308642451531069644694525796001528107413149465208186610731556702770899828269155327228878617341133978560795499591081437796761600000000000 - (2122014540018932562224847364231125370313536036162166579747547291740598982968061309629727054134406145811752051115150103039595859792055564305869176885777 : Int) * 543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875) * (58454327050950261111028162059281260735417584887091775270598562487505292618221415797919668015572066034976117974192121160389809508752081107962426210385920000000000 : Int) = (-23668742874203815954709704076098837290634887095699555502164770975368941778559292578863280084505236619150014938075485228710647760037999674989700259186878761108139 : Int) * 543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875 * 1265245174262992664740869308642451531069644694525796001528107413149465208186610731556702770899828269155327228878617341133978560795499591081437796761600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P08LogY) * q11EdgeS002G010082P08LogP6) / ((1 : Rat) - (q11EdgeS002G010082P08LogY ^ 2))))) = N3.frac (-23668742874203815954709704076098837290634887095699555502164770975368941778559292578863280084505236619150014938075485228710647760037999674989700259186878761108139) (58454327050950261111028162059281260735417584887091775270598562487505292618221415797919668015572066034976117974192121160389809508752081107962426210385920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G010082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (58454327050950261111028162059281260735417584887091775270598562487505292618221415797919668015572066034976117974192121160389809508752081107962426210385920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2854215188034680718311921975550842809346561762065028089384695433960219366124092568257796289822854786864068260458599666034658667419535210349727842304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23668742874203815954709704076098837290634887095699555502164770975368941778559292578863280084505236619150014938075485228710647760037999674989700259186878761108139 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 58454327050950261111028162059281260735417584887091775270598562487505292618221415797919668015572066034976117974192121160389809508752081107962426210385920000000000) * (2854215188034680718311921975550842809346561762065028089384695433960219366124092568257796289822854786864068260458599666034658667419535210349727842304000000000000000000000 : Int) = (822690874643129887791503439334305068859843917496190403718253253812025293442248958428091034580404174397308666665027102299627876242613068058476750001997525653419712567393 : Int) * 58454327050950261111028162059281260735417584887091775270598562487505292618221415797919668015572066034976117974192121160389809508752081107962426210385920000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P08LogY) * q11EdgeS002G010082P08LogP6) / ((1 : Rat) - (q11EdgeS002G010082P08LogY ^ 2))))) + ((q11EdgeS002G010082P08LogK : Rat) * L2.lo)) = N3.frac (822690874643129887791503439334305068859843917496190403718253253812025293442248958428091034580404174397308666665027102299627876242613068058476750001997525653419712567393) (2854215188034680718311921975550842809346561762065028089384695433960219366124092568257796289822854786864068260458599666034658667419535210349727842304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1265245174262992664740869308642451531069644694525796001528107413149465208186610731556702770899828269155327228878617341133978560795499591081437796761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (292271635254751305555140810296406303677087924435458876352992812437526463091107078989598340077860330174880589870960605801949047543760405539812131051929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-220133930449314933818424092555765742871300905724546999809757067889509493463240946345549662653930575908561625324943071786510203556688548728 : Int) * 1265245174262992664740869308642451531069644694525796001528107413149465208186610731556702770899828269155327228878617341133978560795499591081437796761600000000000 + (2122014540018932562224847364231125370313536036162166579747547291740598982968061309629727054134406145811752051115150103039595859792055564305869176885777 : Int) * 543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875) * (292271635254751305555140810296406303677087924435458876352992812437526463091107078989598340077860330174880589870960605801949047543760405539812131051929600000000000 : Int) = (-118343713390648362284801676632614704178394514393644128803902895033477860108639732763072075373592284085654435325347978528353891195896711151018830586622834084311721 : Int) * 543661354858806165190457639601003523070622703818367230547609156378437018406653140103896394352057972775900164990761923451436827641748046875 * 1265245174262992664740869308642451531069644694525796001528107413149465208186610731556702770899828269155327228878617341133978560795499591081437796761600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P08LogY) * q11EdgeS002G010082P08LogP6) / ((1 : Rat) - (q11EdgeS002G010082P08LogY ^ 2))))) = N3.frac (-118343713390648362284801676632614704178394514393644128803902895033477860108639732763072075373592284085654435325347978528353891195896711151018830586622834084311721) (292271635254751305555140810296406303677087924435458876352992812437526463091107078989598340077860330174880589870960605801949047543760405539812131051929600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (292271635254751305555140810296406303677087924435458876352992812437526463091107078989598340077860330174880589870960605801949047543760405539812131051929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733414748079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (292271635254751305555140810296406303677087924435458876352992812437526463091107078989598340077860330174880589870960605801949047543760405539812131051929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-118343713390648362284801676632614704178394514393644128803902895033477860108639732763072075373592284085654435325347978528353891195896711151018830586622834084311721 : Int) * 733414748079 + (1 : Int) * 292271635254751305555140810296406303677087924435458876352992812437526463091107078989598340077860330174880589870960605801949047543760405539812131051929600000000000) * (292271635254751305555140810296406303677087924435458876352992812437526463091107078989598340077860330174880589870960605801949047543760405539812131051929600000000000 : Int) = (-118343713390249854297308535610390287892807798298434468044648711510607234231709934483622078528269712812111709675706412739238784788925664474721222622360434084311721 : Int) * 292271635254751305555140810296406303677087924435458876352992812437526463091107078989598340077860330174880589870960605801949047543760405539812131051929600000000000 * 733414748079 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P08LogY) * q11EdgeS002G010082P08LogP6) / ((1 : Rat) - (q11EdgeS002G010082P08LogY ^ 2))))) + ((q11EdgeS002G010082P08LogUp - q11EdgeS002G010082P08LogDown) / q11EdgeS002G010082P08LogDown)) = N3.frac (-118343713390249854297308535610390287892807798298434468044648711510607234231709934483622078528269712812111709675706412739238784788925664474721222622360434084311721) (292271635254751305555140810296406303677087924435458876352992812437526463091107078989598340077860330174880589870960605801949047543760405539812131051929600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G010082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (292271635254751305555140810296406303677087924435458876352992812437526463091107078989598340077860330174880589870960605801949047543760405539812131051929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2854215188034680718311921975550842809346561762065028089384695433960219366124092568257796289822854786864068260458599666034658667419535210349727842304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-118343713390249854297308535610390287892807798298434468044648711510607234231709934483622078528269712812111709675706412739238784788925664474721222622360434084311721 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 292271635254751305555140810296406303677087924435458876352992812437526463091107078989598340077860330174880589870960605801949047543760405539812131051929600000000000) * (2854215188034680718311921975550842809346561762065028089384695433960219366124092568257796289822854786864068260458599666034658667419535210349727842304000000000000000000000 : Int) = (822690884220954355335763755792885633956736280683297003033216450010003160018806782872737991195126609579222371301246572363000284456824928468918426966037761266396139628447 : Int) * 292271635254751305555140810296406303677087924435458876352992812437526463091107078989598340077860330174880589870960605801949047543760405539812131051929600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P08LogY) * q11EdgeS002G010082P08LogP6) / ((1 : Rat) - (q11EdgeS002G010082P08LogY ^ 2))))) + ((q11EdgeS002G010082P08LogUp - q11EdgeS002G010082P08LogDown) / q11EdgeS002G010082P08LogDown)) + ((q11EdgeS002G010082P08LogK : Rat) * L2.hi)) = N3.frac (822690884220954355335763755792885633956736280683297003033216450010003160018806782872737991195126609579222371301246572363000284456824928468918426966037761266396139628447) (2854215188034680718311921975550842809346561762065028089384695433960219366124092568257796289822854786864068260458599666034658667419535210349727842304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2854215188034680718311921975550842809346561762065028089384695433960219366124092568257796289822854786864068260458599666034658667419535210349727842304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (316920106979 : Int) * 2854215188034680718311921975550842809346561762065028089384695433960219366124092568257796289822854786864068260458599666034658667419535210349727842304000000000000000000000 ≤ (822690874643129887791503439334305068859843917496190403718253253812025293442248958428091034580404174397308666665027102299627876242613068058476750001997525653419712567393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2291292011509299502090106508129499408049511028649586766262856373616225209951267854363670931427478802678296820382621486232692418212227563227988843099826185900321530707968 rfl
  have hInt115 : (822690874643129887791503439334305068859843917496190403718253253812025293442248958428091034580404174397308666665027102299627876242613068058476750001997525653419712567393 : Int) * 1099511627776 < ((316920106979 : Int)+1) * 2854215188034680718311921975550842809346561762065028089384695433960219366124092568257796289822854786864068260458599666034658667419535210349727842304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562923176525381216221815467421343401297050733415441323121839060343994156172824713894125358395375984185771440075978179801966249207307647121738999204173814099678469292031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P08LogY) * q11EdgeS002G010082P08LogP6) / ((1 : Rat) - (q11EdgeS002G010082P08LogY ^ 2))))) + ((q11EdgeS002G010082P08LogK : Rat) * L2.lo))) = N3.frac (316920106979) 1099511627776 := root129_rdn_cert (316920106979 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2854215188034680718311921975550842809346561762065028089384695433960219366124092568257796289822854786864068260458599666034658667419535210349727842304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((316920110670 : Int)-1) * 2854215188034680718311921975550842809346561762065028089384695433960219366124092568257796289822854786864068260458599666034658667419535210349727842304000000000000000000000 < (822690884220954355335763755792885633956736280683297003033216450010003160018806782872737991195126609579222371301246572363000284456824928468918426966037761266396139628447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1166619025927590806352817537641586326155565277122927301907003499617602290172709460193276678385903333598563184312552250035445576937321078575292017722102652116340804943871 rfl
  have hInt119 : (822690884220954355335763755792885633956736280683297003033216450010003160018806782872737991195126609579222371301246572363000284456824928468918426966037761266396139628447 : Int) * 1099511627776 ≤ (316920110670 : Int) * 2854215188034680718311921975550842809346561762065028089384695433960219366124092568257796289822854786864068260458599666034658667419535210349727842304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1687596162107089911959104437909256483190996484942100787477691934342617075951383108064519611436951453265505076146047415999213090482214131774435824581897347883659195056128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P08LogY) * q11EdgeS002G010082P08LogP6) / ((1 : Rat) - (q11EdgeS002G010082P08LogY ^ 2))))) + ((q11EdgeS002G010082P08LogUp - q11EdgeS002G010082P08LogDown) / q11EdgeS002G010082P08LogDown)) + ((q11EdgeS002G010082P08LogK : Rat) * L2.hi))) = N3.frac (316920110670) 1099511627776 := root129_rup_cert (316920110670 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G010082P08LogPositive.lo = N3.frac (316920106979) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G010082P08LogPositive.hi = N3.frac (158460055335) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (316920106979 : Int) * 1099511627776 = (316920106979 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P08LogY) * q11EdgeS002G010082P08LogP6) / ((1 : Rat) - (q11EdgeS002G010082P08LogY ^ 2))))) + ((q11EdgeS002G010082P08LogK : Rat) * L2.lo))) = q11EdgeS002G010082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (316920110670 : Int) * 549755813888 = (158460055335 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G010082P08LogY * q11EdgeS002G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P08LogY) * q11EdgeS002G010082P08LogP6) / ((1 : Rat) - (q11EdgeS002G010082P08LogY ^ 2))))) + ((q11EdgeS002G010082P08LogUp - q11EdgeS002G010082P08LogDown) / q11EdgeS002G010082P08LogDown)) + ((q11EdgeS002G010082P08LogK : Rat) * L2.hi))) = q11EdgeS002G010082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G010082P08LogValue : QI := ⟨((316920106979 : Rat) / 1099511627776), ((158460055335 : Rat) / 549755813888)⟩
theorem q11EdgeS002G010082P08LogValue_exact : logI q11EdgeS002G010082P08LogArgument = q11EdgeS002G010082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082P08LogArgument q11EdgeS002G010082P08LogK q11EdgeS002G010082P08LogPositive q11EdgeS002G010082P08LogValue q11EdgeS002G010082P08LogK_exact q11EdgeS002G010082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P08LogArgument = N3.frac (86208106627203955323108390282822013441) (64620200161885910767461520986025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt7 : (0 : Int) * 64620200161885910767461520986025000000 < (86208106627203955323108390282822013441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86208106627203955323108390282822013440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P08LogPositive.lo = N3.frac (316920106979) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G010082P08LogPositive.hi = N3.frac (158460055335) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G010082P08LogValue.lo = N3.frac (316920106979) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G010082P08LogValue.hi = N3.frac (158460055335) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316920106979 : Int) * 1099511627776 = (316920106979 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G010082P08LogPositive.lo = q11EdgeS002G010082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158460055335 : Int) * 549755813888 = (158460055335 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G010082P08LogPositive.hi = q11EdgeS002G010082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082P08AtanMagnitude : Rat := ((9197055590402070271 : Rat) / 1273685634000000000)
def q11EdgeS002G010082P08AtanReduced : Rat := ((1273685634000000000 : Rat) / 9197055590402070271)
def q11EdgeS002G010082P08AtanRatio : Rat := ((-4102313054402070271 : Rat) / 38061907995608281084)
def q11EdgeS002G010082P08AtanDown : Rat := ((-59252690441 : Rat) / 549755813888)
def q11EdgeS002G010082P08AtanUp : Rat := ((-118505380881 : Rat) / 1099511627776)
def q11EdgeS002G010082P08AtanIndex : Nat := 1
theorem q11EdgeS002G010082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082P08AtanArgument = q11EdgeS002G010082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082P08AtanArgument = N3.frac (9197055590402070271) (1273685634000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (0 : Int) * 1273685634000000000 ≤ (9197055590402070271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9197055590402070271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082P08AtanMagnitude = N3.frac (9197055590402070271) (1273685634000000000) := rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9197055590402070271 : Int) * 1273685634000000000 = (9197055590402070271 : Int) * 1273685634000000000 := rfl
  have hBridge11 : q11EdgeS002G010082P08AtanArgument = q11EdgeS002G010082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082P08AtanMagnitude = q11EdgeS002G010082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G010082P08AtanMagnitude = N3.frac (9197055590402070271) (1273685634000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (1 : Int) * 1273685634000000000 < (9197055590402070271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7923369956402070270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9197055590402070271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9197055590402070271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1273685634000000000 * (9197055590402070271 : Int) = (1273685634000000000 : Int) * 1 * (9197055590402070271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082P08AtanMagnitude) = N3.frac (1273685634000000000) (9197055590402070271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082P08AtanReduced = N3.frac (1273685634000000000) (9197055590402070271) := rfl
  have hInt14 : (9197055590402070271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9197055590402070271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1273685634000000000 : Int) * 9197055590402070271 = (1273685634000000000 : Int) * 9197055590402070271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082P08AtanMagnitude) = q11EdgeS002G010082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082P08AtanIndex_exact : atIdx q11EdgeS002G010082P08AtanReduced = q11EdgeS002G010082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G010082P08AtanReduced = N3.frac (1273685634000000000) (9197055590402070271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9197055590402070271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9197055590402070270 rfl
  have hInt12 : (1 : Int) * 9197055590402070271 ≤ (1273685634000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 992429481597929729 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G010082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9197055590402070271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9197055590402070270 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1273685634000000000 : Int) * 8 < (3 : Int) * 9197055590402070271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17401681699206210812 rfl
  have hBridge25 : q11EdgeS002G010082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G010082P08AtanIndex]
theorem q11EdgeS002G010082P08AtanRatio_exact : (q11EdgeS002G010082P08AtanReduced - (q11EdgeS002G010082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082P08AtanReduced * ((q11EdgeS002G010082P08AtanIndex : Rat) / 4)) = q11EdgeS002G010082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G010082P08AtanReduced = N3.frac (1273685634000000000) (9197055590402070271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G010082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G010082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G010082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9197055590402070271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36788222361608281084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1273685634000000000 : Int) * 4 - (1 : Int) * 9197055590402070271) * (36788222361608281084 : Int) = (-4102313054402070271 : Int) * 9197055590402070271 * 4 := rfl
  have hBridge16 : (q11EdgeS002G010082P08AtanReduced - ((q11EdgeS002G010082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4102313054402070271) (36788222361608281084) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9197055590402070271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9197055590402070271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1273685634000000000 : Int) * (1 : Int) * (9197055590402070271 : Int) = (318421408500000000 : Int) * 9197055590402070271 * 4 := rfl
  have hBridge22 : (q11EdgeS002G010082P08AtanReduced * ((q11EdgeS002G010082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (318421408500000000) (9197055590402070271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9197055590402070271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9197055590402070271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9197055590402070271 + (318421408500000000 : Int) * 1) * (9197055590402070271 : Int) = (9515476998902070271 : Int) * 1 * 9197055590402070271 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082P08AtanReduced * ((q11EdgeS002G010082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9515476998902070271) (9197055590402070271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36788222361608281084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9197055590402070271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38061907995608281084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9515476998902070271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4102313054402070271 : Int) * 9197055590402070271 * (38061907995608281084 : Int) = (-4102313054402070271 : Int) * 36788222361608281084 * (9515476998902070271 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P08AtanReduced - ((q11EdgeS002G010082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P08AtanReduced * ((q11EdgeS002G010082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4102313054402070271) (38061907995608281084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082P08AtanRatio = N3.frac (-4102313054402070271) (38061907995608281084) := rfl
  have hInt35 : (38061907995608281084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (38061907995608281084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4102313054402070271 : Int) * 38061907995608281084 = (-4102313054402070271 : Int) * 38061907995608281084 := rfl
  have hBridge38 : ((q11EdgeS002G010082P08AtanReduced - ((q11EdgeS002G010082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P08AtanReduced * ((q11EdgeS002G010082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082P08AtanDown_exact : rdn q11EdgeS002G010082P08AtanRatio = q11EdgeS002G010082P08AtanDown := by
  have hBridge1 : q11EdgeS002G010082P08AtanRatio = N3.frac (-4102313054402070271) (38061907995608281084) := rfl
  have hInt2 : 0 < (38061907995608281084 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-118505380882 : Int) * 38061907995608281084 ≤ (-4102313054402070271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22845807081188388792 rfl
  have hInt4 : (-4102313054402070271 : Int) * 1099511627776 < ((-118505380882 : Int)+1) * 38061907995608281084 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15216100914419892291 rfl
  have hBridge5 : (rdn q11EdgeS002G010082P08AtanRatio) = N3.frac (-118505380882) 1099511627776 := root129_rdn_cert (-118505380882 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-118505380882 : Int) * 549755813888 = (-59252690441 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082P08AtanRatio) = q11EdgeS002G010082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082P08AtanUp_exact : rup q11EdgeS002G010082P08AtanRatio = q11EdgeS002G010082P08AtanUp := by
  have hBridge1 : q11EdgeS002G010082P08AtanRatio = N3.frac (-4102313054402070271) (38061907995608281084) := rfl
  have hInt2 : 0 < (38061907995608281084 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-118505380881 : Int)-1) * 38061907995608281084 < (-4102313054402070271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22845807081188388791 rfl
  have hInt4 : (-4102313054402070271 : Int) * 1099511627776 ≤ (-118505380881 : Int) * 38061907995608281084 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15216100914419892292 rfl
  have hBridge5 : (rup q11EdgeS002G010082P08AtanRatio) = N3.frac (-118505380881) 1099511627776 := root129_rup_cert (-118505380881 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P08AtanUp = N3.frac (-118505380881) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-118505380881 : Int) * 1099511627776 = (-118505380881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082P08AtanRatio) = q11EdgeS002G010082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082P08AtanH0 : Rat := ((1243455501329527171983176553047858471829353474160610337254823762797333414903580282502286355297940406728382068789216684931 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G010082P08AtanH1 : Rat := ((1367193741001104654571645275590323497465386555482247470588955709962645564819093431737604773906029 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G010082P08AtanH2 : Rat := ((2710616613097264381715632055291380219364870240324091078270533573075808931 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G010082P08AtanH3 : Rat := ((8962113331764814453250785520269665423295122757279 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G010082P08AtanH4 : Rat := ((3292948072019757475471655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G010082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P08AtanP1 : Rat := ((3510881324496972774481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G010082P08AtanP2 : Rat := ((12326287674701617841170595324263342884819361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G010082P08AtanP3 : Rat := ((43276133197487126735898458434263814939254217019466472252675526641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G010082P08AtanP4 : Rat := ((151937367839501016971451465348467439789586768286952486585226258617520911234225600448321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G010082P08AtanP5 : Rat := ((533434067240931085206613071975290789083215569489698709115484646505130053641989052870804644757284244828096401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G010082P08AtanP6 : Rat := ((1872823704526647363822360349793164934370087435314856836178775625441489545735389550894752270415436950474376386729482867306700742881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G010082P08AtanH6_exact : hsum (-q11EdgeS002G010082P08AtanDown ^ 2) 6 0 = q11EdgeS002G010082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge8 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (-3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082P08AtanH5_exact : hsum (-q11EdgeS002G010082P08AtanDown ^ 2) 5 1 = q11EdgeS002G010082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge8 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (-3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3510881324496972774481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH6)) = q11EdgeS002G010082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P08AtanDown ^ 2) 5 0 q11EdgeS002G010082P08AtanH6 q11EdgeS002G010082P08AtanH5 q11EdgeS002G010082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4335329a0e8ee14 : q11EdgeS002G010082P08AtanH4 = N3.frac (3292948072019757475471655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanH4_exact : hsum (-q11EdgeS002G010082P08AtanDown ^ 2) 4 2 = q11EdgeS002G010082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge8 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (-3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P08AtanH4 = N3.frac (3292948072019757475471655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c4335329a0e8ee14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3510881324496972774481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3510881324496972774481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH5) = N3.frac (-3510881324496972774481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3510881324496972774481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3292948072019757475471655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH5)) = N3.frac (3292948072019757475471655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3292948072019757475471655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3292948072019757475471655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH5)) = q11EdgeS002G010082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P08AtanDown ^ 2) 4 1 q11EdgeS002G010082P08AtanH5 q11EdgeS002G010082P08AtanH4 q11EdgeS002G010082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a98f95f43cc0e35c : q11EdgeS002G010082P08AtanH3 = N3.frac (8962113331764814453250785520269665423295122757279) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanH3_exact : hsum (-q11EdgeS002G010082P08AtanDown ^ 2) 3 3 = q11EdgeS002G010082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge8 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (-3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P08AtanH3 = N3.frac (8962113331764814453250785520269665423295122757279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a98f95f43cc0e35c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P08AtanH4 = N3.frac (3292948072019757475471655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c4335329a0e8ee14
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3510881324496972774481 : Int) * (3292948072019757475471655 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11561149888592479019216340308905108689422836055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH4) = N3.frac (-11561149888592479019216340308905108689422836055) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11561149888592479019216340308905108689422836055 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8962113331764814453250785520269665423295122757279 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH4)) = N3.frac (8962113331764814453250785520269665423295122757279) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8962113331764814453250785520269665423295122757279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8962113331764814453250785520269665423295122757279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH4)) = q11EdgeS002G010082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P08AtanDown ^ 2) 3 2 q11EdgeS002G010082P08AtanH4 q11EdgeS002G010082P08AtanH3 q11EdgeS002G010082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b4c43630bcec4a19 : q11EdgeS002G010082P08AtanH2 = N3.frac (2710616613097264381715632055291380219364870240324091078270533573075808931) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanH2_exact : hsum (-q11EdgeS002G010082P08AtanDown ^ 2) 2 4 = q11EdgeS002G010082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge8 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (-3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P08AtanH2 = N3.frac (2710616613097264381715632055291380219364870240324091078270533573075808931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b4c43630bcec4a19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P08AtanH3 = N3.frac (8962113331764814453250785520269665423295122757279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a98f95f43cc0e35c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3510881324496972774481 : Int) * (8962113331764814453250785520269665423295122757279 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-4494988046359775621706253234064371961153782531076399514765203909742457 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH3) = N3.frac (-4494988046359775621706253234064371961153782531076399514765203909742457) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-4494988046359775621706253234064371961153782531076399514765203909742457 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2710616613097264381715632055291380219364870240324091078270533573075808931 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH3)) = N3.frac (2710616613097264381715632055291380219364870240324091078270533573075808931) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2710616613097264381715632055291380219364870240324091078270533573075808931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2710616613097264381715632055291380219364870240324091078270533573075808931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH3)) = q11EdgeS002G010082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P08AtanDown ^ 2) 2 3 q11EdgeS002G010082P08AtanH3 q11EdgeS002G010082P08AtanH2 q11EdgeS002G010082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_54d647727aede7ba : q11EdgeS002G010082P08AtanH1 = N3.frac (1367193741001104654571645275590323497465386555482247470588955709962645564819093431737604773906029) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanH1_exact : hsum (-q11EdgeS002G010082P08AtanDown ^ 2) 1 5 = q11EdgeS002G010082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge8 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (-3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P08AtanH1 = N3.frac (1367193741001104654571645275590323497465386555482247470588955709962645564819093431737604773906029) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_54d647727aede7ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P08AtanH2 = N3.frac (2710616613097264381715632055291380219364870240324091078270533573075808931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b4c43630bcec4a19
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3510881324496972774481 : Int) * (2710616613097264381715632055291380219364870240324091078270533573075808931 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-9516653244794421972021058464270638899637843692938885040973451329019492812960047769382508689811 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH2) = N3.frac (-9516653244794421972021058464270638899637843692938885040973451329019492812960047769382508689811) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-9516653244794421972021058464270638899637843692938885040973451329019492812960047769382508689811 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1367193741001104654571645275590323497465386555482247470588955709962645564819093431737604773906029 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH2)) = N3.frac (1367193741001104654571645275590323497465386555482247470588955709962645564819093431737604773906029) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1367193741001104654571645275590323497465386555482247470588955709962645564819093431737604773906029 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1367193741001104654571645275590323497465386555482247470588955709962645564819093431737604773906029 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH2)) = q11EdgeS002G010082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P08AtanDown ^ 2) 1 4 q11EdgeS002G010082P08AtanH2 q11EdgeS002G010082P08AtanH1 q11EdgeS002G010082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1a6fb334f6fe8950 : q11EdgeS002G010082P08AtanH0 = N3.frac (1243455501329527171983176553047858471829353474160610337254823762797333414903580282502286355297940406728382068789216684931) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanH0_exact : hsum (-q11EdgeS002G010082P08AtanDown ^ 2) 0 6 = q11EdgeS002G010082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge8 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (-3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P08AtanH0 = N3.frac (1243455501329527171983176553047858471829353474160610337254823762797333414903580282502286355297940406728382068789216684931) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1a6fb334f6fe8950
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P08AtanH1 = N3.frac (1367193741001104654571645275590323497465386555482247470588955709962645564819093431737604773906029) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_54d647727aede7ba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3510881324496972774481 : Int) * (1367193741001104654571645275590323497465386555482247470588955709962645564819093431737604773906029 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-4800054972249929461823437324691213515572665927735013185778172249171050817451349667317599656813720772371905943703245949 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH1) = N3.frac (-4800054972249929461823437324691213515572665927735013185778172249171050817451349667317599656813720772371905943703245949) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-4800054972249929461823437324691213515572665927735013185778172249171050817451349667317599656813720772371905943703245949 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1243455501329527171983176553047858471829353474160610337254823762797333414903580282502286355297940406728382068789216684931 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH1)) = N3.frac (1243455501329527171983176553047858471829353474160610337254823762797333414903580282502286355297940406728382068789216684931) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1243455501329527171983176553047858471829353474160610337254823762797333414903580282502286355297940406728382068789216684931 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1243455501329527171983176553047858471829353474160610337254823762797333414903580282502286355297940406728382068789216684931 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P08AtanDown ^ 2)) * q11EdgeS002G010082P08AtanH1)) = q11EdgeS002G010082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P08AtanDown ^ 2) 0 5 q11EdgeS002G010082P08AtanH1 q11EdgeS002G010082P08AtanH0 q11EdgeS002G010082P08AtanH1_exact hBridge33
theorem q11EdgeS002G010082P08AtanP0_exact : (q11EdgeS002G010082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G010082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a52ba5ce0f4be9b7 : q11EdgeS002G010082P08AtanP1 = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanP1_exact : (q11EdgeS002G010082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G010082P08AtanP1 = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a52ba5ce0f4be9b7
  have hBridge2 : q11EdgeS002G010082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge10 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3510881324496972774481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P08AtanP0 * (q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3510881324496972774481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3510881324496972774481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P08AtanP0 * (q11EdgeS002G010082P08AtanDown ^ 2)) = q11EdgeS002G010082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P08AtanDown ^ 2) 0 q11EdgeS002G010082P08AtanP0 q11EdgeS002G010082P08AtanP1 q11EdgeS002G010082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6042a0d93adcc9de : q11EdgeS002G010082P08AtanP2 = N3.frac (12326287674701617841170595324263342884819361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanP2_exact : (q11EdgeS002G010082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G010082P08AtanP2 = N3.frac (12326287674701617841170595324263342884819361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6042a0d93adcc9de
  have hBridge2 : q11EdgeS002G010082P08AtanP1 = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a52ba5ce0f4be9b7
  have hBridge3 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge10 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3510881324496972774481 : Int) * (3510881324496972774481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12326287674701617841170595324263342884819361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P08AtanP1 * (q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (12326287674701617841170595324263342884819361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12326287674701617841170595324263342884819361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12326287674701617841170595324263342884819361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P08AtanP1 * (q11EdgeS002G010082P08AtanDown ^ 2)) = q11EdgeS002G010082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P08AtanDown ^ 2) 1 q11EdgeS002G010082P08AtanP1 q11EdgeS002G010082P08AtanP2 q11EdgeS002G010082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0529dcff941e8d21 : q11EdgeS002G010082P08AtanP3 = N3.frac (43276133197487126735898458434263814939254217019466472252675526641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanP3_exact : (q11EdgeS002G010082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G010082P08AtanP3 = N3.frac (43276133197487126735898458434263814939254217019466472252675526641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0529dcff941e8d21
  have hBridge2 : q11EdgeS002G010082P08AtanP2 = N3.frac (12326287674701617841170595324263342884819361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6042a0d93adcc9de
  have hBridge3 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge10 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12326287674701617841170595324263342884819361 : Int) * (3510881324496972774481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (43276133197487126735898458434263814939254217019466472252675526641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P08AtanP2 * (q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (43276133197487126735898458434263814939254217019466472252675526641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43276133197487126735898458434263814939254217019466472252675526641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (43276133197487126735898458434263814939254217019466472252675526641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P08AtanP2 * (q11EdgeS002G010082P08AtanDown ^ 2)) = q11EdgeS002G010082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P08AtanDown ^ 2) 2 q11EdgeS002G010082P08AtanP2 q11EdgeS002G010082P08AtanP3 q11EdgeS002G010082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_26ddf1066af4ca62 : q11EdgeS002G010082P08AtanP4 = N3.frac (151937367839501016971451465348467439789586768286952486585226258617520911234225600448321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanP4_exact : (q11EdgeS002G010082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G010082P08AtanP4 = N3.frac (151937367839501016971451465348467439789586768286952486585226258617520911234225600448321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_26ddf1066af4ca62
  have hBridge2 : q11EdgeS002G010082P08AtanP3 = N3.frac (43276133197487126735898458434263814939254217019466472252675526641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0529dcff941e8d21
  have hBridge3 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge10 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43276133197487126735898458434263814939254217019466472252675526641 : Int) * (3510881324496972774481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (151937367839501016971451465348467439789586768286952486585226258617520911234225600448321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P08AtanP3 * (q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (151937367839501016971451465348467439789586768286952486585226258617520911234225600448321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151937367839501016971451465348467439789586768286952486585226258617520911234225600448321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (151937367839501016971451465348467439789586768286952486585226258617520911234225600448321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P08AtanP3 * (q11EdgeS002G010082P08AtanDown ^ 2)) = q11EdgeS002G010082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P08AtanDown ^ 2) 3 q11EdgeS002G010082P08AtanP3 q11EdgeS002G010082P08AtanP4 q11EdgeS002G010082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6787cbf8317971ea : q11EdgeS002G010082P08AtanP5 = N3.frac (533434067240931085206613071975290789083215569489698709115484646505130053641989052870804644757284244828096401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanP5_exact : (q11EdgeS002G010082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G010082P08AtanP5 = N3.frac (533434067240931085206613071975290789083215569489698709115484646505130053641989052870804644757284244828096401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6787cbf8317971ea
  have hBridge2 : q11EdgeS002G010082P08AtanP4 = N3.frac (151937367839501016971451465348467439789586768286952486585226258617520911234225600448321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_26ddf1066af4ca62
  have hBridge3 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge10 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151937367839501016971451465348467439789586768286952486585226258617520911234225600448321 : Int) * (3510881324496972774481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (533434067240931085206613071975290789083215569489698709115484646505130053641989052870804644757284244828096401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P08AtanP4 * (q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (533434067240931085206613071975290789083215569489698709115484646505130053641989052870804644757284244828096401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (533434067240931085206613071975290789083215569489698709115484646505130053641989052870804644757284244828096401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (533434067240931085206613071975290789083215569489698709115484646505130053641989052870804644757284244828096401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P08AtanP4 * (q11EdgeS002G010082P08AtanDown ^ 2)) = q11EdgeS002G010082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P08AtanDown ^ 2) 4 q11EdgeS002G010082P08AtanP4 q11EdgeS002G010082P08AtanP5 q11EdgeS002G010082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_323bb743239e2ae4 : q11EdgeS002G010082P08AtanP6 = N3.frac (1872823704526647363822360349793164934370087435314856836178775625441489545735389550894752270415436950474376386729482867306700742881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanP6_exact : (q11EdgeS002G010082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G010082P08AtanP6 = N3.frac (1872823704526647363822360349793164934370087435314856836178775625441489545735389550894752270415436950474376386729482867306700742881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_323bb743239e2ae4
  have hBridge2 : q11EdgeS002G010082P08AtanP5 = N3.frac (533434067240931085206613071975290789083215569489698709115484646505130053641989052870804644757284244828096401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6787cbf8317971ea
  have hBridge3 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59252690441 : Int) * (-59252690441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3510881324496972774481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P08AtanDown ^ 2) = (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanDown) := pow_two q11EdgeS002G010082P08AtanDown
  have hBridge10 : (q11EdgeS002G010082P08AtanDown ^ 2) = N3.frac (3510881324496972774481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (533434067240931085206613071975290789083215569489698709115484646505130053641989052870804644757284244828096401 : Int) * (3510881324496972774481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1872823704526647363822360349793164934370087435314856836178775625441489545735389550894752270415436950474376386729482867306700742881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P08AtanP5 * (q11EdgeS002G010082P08AtanDown ^ 2)) = N3.frac (1872823704526647363822360349793164934370087435314856836178775625441489545735389550894752270415436950474376386729482867306700742881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1872823704526647363822360349793164934370087435314856836178775625441489545735389550894752270415436950474376386729482867306700742881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1872823704526647363822360349793164934370087435314856836178775625441489545735389550894752270415436950474376386729482867306700742881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P08AtanP5 * (q11EdgeS002G010082P08AtanDown ^ 2)) = q11EdgeS002G010082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P08AtanDown ^ 2) 5 q11EdgeS002G010082P08AtanP5 q11EdgeS002G010082P08AtanP6 q11EdgeS002G010082P08AtanP5_exact hBridge19
def q11EdgeS002G010082P08AtanSeries : QI := ⟨((-289481848380924104988820105759449632444185245267567504788787720991259501159293845448121164237613905800258232235060831499184248326284803431560504874169712007 : Rat) / (6435 * 2 ^ 507)), ((-289481848378362041240365079054775334602471640165524112419157324463011664311858349175208915664659911542222192784049822312689224562024268457600684590821884537 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G010082P08AtanShifted : QI := ⟨((35384758441673431850239177527547466676081406430910238431259477993566213097811285797408751240728843231199375918668812033470922771475507652188660745893322367304722748071721 : Rat) / (613689422607421875 * 2 ^ 507)), ((35384758441917769290143150101447506931885328443335594925116480630401057692675052576455677314165503896021815424274987518969266091580575127749570438952409856537771309474007 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G010082P08AtanPositive : QI := ⟨((368517532616614892016584120892298978435885193563010780596085080590870865336494549345429889575132196848374753109448734132994831555247900308339711298955914364714407117774633 : Rat) / (613689422607421875 * 2 ^ 507)), ((368517532616859229457773754389161156932261312578554154701301585886780851650128151326728928745484389786187539480540578151895637998666007887473882286318759941367998225260759 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G010082P08AtanValue : QI := ⟨((1575801616563 : Rat) / 1099511627776), ((1575801616565 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_66c62353b03675f5 : q11EdgeS002G010082P08AtanSeries.lo = N3.frac (-289481848380924104988820105759449632444185245267567504788787720991259501159293845448121164237613905800258232235060831499184248326284803431560504874169712007) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9940e6d63353683d : q11EdgeS002G010082P08AtanSeries.hi = N3.frac (-289481848378362041240365079054775334602471640165524112419157324463011664311858349175208915664659911542222192784049822312689224562024268457600684590821884537) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanSeries_exact : atser q11EdgeS002G010082P08AtanRatio = q11EdgeS002G010082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082P08AtanRatio q11EdgeS002G010082P08AtanDown q11EdgeS002G010082P08AtanUp q11EdgeS002G010082P08AtanH0 q11EdgeS002G010082P08AtanP6 q11EdgeS002G010082P08AtanSeries
    q11EdgeS002G010082P08AtanDown_exact q11EdgeS002G010082P08AtanUp_exact q11EdgeS002G010082P08AtanH0_exact q11EdgeS002G010082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P08AtanDown = N3.frac (-59252690441) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G010082P08AtanUp = N3.frac (-118505380881) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082P08AtanH0 = N3.frac (1243455501329527171983176553047858471829353474160610337254823762797333414903580282502286355297940406728382068789216684931) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1a6fb334f6fe8950
  have hBridge7 : q11EdgeS002G010082P08AtanP6 = N3.frac (1872823704526647363822360349793164934370087435314856836178775625441489545735389550894752270415436950474376386729482867306700742881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_323bb743239e2ae4
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-59252690441 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59252690440 rfl
  have hBridge11 : q11EdgeS002G010082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-59252690441 : Int) * (1243455501329527171983176553047858471829353474160610337254823762797333414903580282502286355297940406728382068789216684931 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-73678083897436937454417328357594173089284000381606536628984682151041209053547258341699302285207003244742456290742623911088772444571 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanH0) = N3.frac (-73678083897436937454417328357594173089284000381606536628984682151041209053547258341699302285207003244742456290742623911088772444571) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G010082P08AtanDown) = N3.frac (59252690441) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-59252690441) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (59252690441 : Int) * (1872823704526647363822360349793164934370087435314856836178775625441489545735389550894752270415436950474376386729482867306700742881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (110969843214884286684135020320246880233886872134814823482333641468680744011396748757712770850307808094211272145402148744537018522952627500521 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G010082P08AtanDown) * q11EdgeS002G010082P08AtanP6) = N3.frac (110969843214884286684135020320246880233886872134814823482333641468680744011396748757712770850307808094211272145402148744537018522952627500521) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (110969843214884286684135020320246880233886872134814823482333641468680744011396748757712770850307808094211272145402148744537018522952627500521 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (110969843214884286684135020320246880233886872134814823482333641468680744011396748757712770850307808094211272145402148744537018522952627500521 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G010082P08AtanDown) * q11EdgeS002G010082P08AtanP6) / (13 : Rat)) = N3.frac (110969843214884286684135020320246880233886872134814823482333641468680744011396748757712770850307808094211272145402148744537018522952627500521) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-73678083897436937454417328357594173089284000381606536628984682151041209053547258341699302285207003244742456290742623911088772444571 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (110969843214884286684135020320246880233886872134814823482333641468680744011396748757712770850307808094211272145402148744537018522952627500521 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-289481848380924104988820105759449632444185245267567504788787720991259501159293845448121164237613905800258232235060831499184248326284803431560504874169712007 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanH0) - (((-q11EdgeS002G010082P08AtanDown) * q11EdgeS002G010082P08AtanP6) / (13 : Rat))) = N3.frac (-289481848380924104988820105759449632444185245267567504788787720991259501159293845448121164237613905800258232235060831499184248326284803431560504874169712007) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-73678083897436937454417328357594173089284000381606536628984682151041209053547258341699302285207003244742456290742623911088772444571 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (110969843214884286684135020320246880233886872134814823482333641468680744011396748757712770850307808094211272145402148744537018522952627500521 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-289481848380814244844037370315632338774068200856135956785374254316011990854239851511549881456343770157116427505047562339760300199027711783222781772944196217 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanH0) + (((-q11EdgeS002G010082P08AtanDown) * q11EdgeS002G010082P08AtanP6) / (13 : Rat))) = N3.frac (-289481848380814244844037370315632338774068200856135956785374254316011990854239851511549881456343770157116427505047562339760300199027711783222781772944196217) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-118505380881 : Int) * 549755813888 - (-59252690441 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G010082P08AtanUp - q11EdgeS002G010082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-289481848380814244844037370315632338774068200856135956785374254316011990854239851511549881456343770157116427505047562339760300199027711783222781772944196217 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-289481848378362041240365079054775334602471640165524112419157324463011664311858349175208915664659911542222192784049822312689224562024268457600684590821884537 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanH0) + (((-q11EdgeS002G010082P08AtanDown) * q11EdgeS002G010082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P08AtanUp - q11EdgeS002G010082P08AtanDown)) = N3.frac (-289481848378362041240365079054775334602471640165524112419157324463011664311858349175208915664659911542222192784049822312689224562024268457600684590821884537) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G010082P08AtanSeries.lo = N3.frac (-289481848380924104988820105759449632444185245267567504788787720991259501159293845448121164237613905800258232235060831499184248326284803431560504874169712007) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66c62353b03675f5
  have hBridge53 : q11EdgeS002G010082P08AtanSeries.hi = N3.frac (-289481848378362041240365079054775334602471640165524112419157324463011664311858349175208915664659911542222192784049822312689224562024268457600684590821884537) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9940e6d63353683d
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-289481848380924104988820105759449632444185245267567504788787720991259501159293845448121164237613905800258232235060831499184248326284803431560504874169712007 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-289481848380924104988820105759449632444185245267567504788787720991259501159293845448121164237613905800258232235060831499184248326284803431560504874169712007 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanH0) - (((-q11EdgeS002G010082P08AtanDown) * q11EdgeS002G010082P08AtanP6) / (13 : Rat))) = q11EdgeS002G010082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-289481848378362041240365079054775334602471640165524112419157324463011664311858349175208915664659911542222192784049822312689224562024268457600684590821884537 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-289481848378362041240365079054775334602471640165524112419157324463011664311858349175208915664659911542222192784049822312689224562024268457600684590821884537 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G010082P08AtanDown * q11EdgeS002G010082P08AtanH0) + (((-q11EdgeS002G010082P08AtanDown) * q11EdgeS002G010082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P08AtanUp - q11EdgeS002G010082P08AtanDown)) = q11EdgeS002G010082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_50da0cd30011a0bd : q11EdgeS002G010082P08AtanShifted.lo = N3.frac (35384758441673431850239177527547466676081406430910238431259477993566213097811285797408751240728843231199375918668812033470922771475507652188660745893322367304722748071721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_249fbdf9690be6bd : q11EdgeS002G010082P08AtanShifted.hi = N3.frac (35384758441917769290143150101447506931885328443335594925116480630401057692675052576455677314165503896021815424274987518969266091580575127749570438952409856537771309474007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanShifted_exact : atanS q11EdgeS002G010082P08AtanReduced = q11EdgeS002G010082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082P08AtanReduced q11EdgeS002G010082P08AtanRatio q11EdgeS002G010082P08AtanIndex q11EdgeS002G010082P08AtanSeries q11EdgeS002G010082P08AtanShifted
    q11EdgeS002G010082P08AtanIndex_exact q11EdgeS002G010082P08AtanRatio_exact q11EdgeS002G010082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G010082P08AtanSeries.lo = N3.frac (-289481848380924104988820105759449632444185245267567504788787720991259501159293845448121164237613905800258232235060831499184248326284803431560504874169712007) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66c62353b03675f5
  have hBridge9 : q11EdgeS002G010082P08AtanSeries.hi = N3.frac (-289481848378362041240365079054775334602471640165524112419157324463011664311858349175208915664659911542222192784049822312689224562024268457600684590821884537) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9940e6d63353683d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-289481848380924104988820105759449632444185245267567504788787720991259501159293845448121164237613905800258232235060831499184248326284803431560504874169712007 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (35384758441673431850239177527547466676081406430910238431259477993566213097811285797408751240728843231199375918668812033470922771475507652188660745893322367304722748071721 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G010082P08AtanSeries.lo) = N3.frac (35384758441673431850239177527547466676081406430910238431259477993566213097811285797408751240728843231199375918668812033470922771475507652188660745893322367304722748071721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-289481848378362041240365079054775334602471640165524112419157324463011664311858349175208915664659911542222192784049822312689224562024268457600684590821884537 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (35384758441917769290143150101447506931885328443335594925116480630401057692675052576455677314165503896021815424274987518969266091580575127749570438952409856537771309474007 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G010082P08AtanSeries.hi) = N3.frac (35384758441917769290143150101447506931885328443335594925116480630401057692675052576455677314165503896021815424274987518969266091580575127749570438952409856537771309474007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G010082P08AtanShifted.lo = N3.frac (35384758441673431850239177527547466676081406430910238431259477993566213097811285797408751240728843231199375918668812033470922771475507652188660745893322367304722748071721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50da0cd30011a0bd
  have hBridge21 : q11EdgeS002G010082P08AtanShifted.hi = N3.frac (35384758441917769290143150101447506931885328443335594925116480630401057692675052576455677314165503896021815424274987518969266091580575127749570438952409856537771309474007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_249fbdf9690be6bd
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (35384758441673431850239177527547466676081406430910238431259477993566213097811285797408751240728843231199375918668812033470922771475507652188660745893322367304722748071721 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (35384758441673431850239177527547466676081406430910238431259477993566213097811285797408751240728843231199375918668812033470922771475507652188660745893322367304722748071721 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G010082P08AtanSeries.lo) = q11EdgeS002G010082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (35384758441917769290143150101447506931885328443335594925116480630401057692675052576455677314165503896021815424274987518969266091580575127749570438952409856537771309474007 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (35384758441917769290143150101447506931885328443335594925116480630401057692675052576455677314165503896021815424274987518969266091580575127749570438952409856537771309474007 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G010082P08AtanSeries.hi) = q11EdgeS002G010082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G010082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d524429e858d2ba5 : q11EdgeS002G010082P08AtanPositive.lo = N3.frac (368517532616614892016584120892298978435885193563010780596085080590870865336494549345429889575132196848374753109448734132994831555247900308339711298955914364714407117774633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a5d0f7b8e66b0a7 : q11EdgeS002G010082P08AtanPositive.hi = N3.frac (368517532616859229457773754389161156932261312578554154701301585886780851650128151326728928745484389786187539480540578151895637998666007887473882286318759941367998225260759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P08AtanPositive_exact : atanP q11EdgeS002G010082P08AtanMagnitude = q11EdgeS002G010082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082P08AtanMagnitude q11EdgeS002G010082P08AtanReduced q11EdgeS002G010082P08AtanShifted q11EdgeS002G010082P08AtanPositive
    q11EdgeS002G010082P08AtanReduced_exact q11EdgeS002G010082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P08AtanMagnitude = N3.frac (9197055590402070271) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (1 : Int) * 1273685634000000000 < (9197055590402070271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7923369956402070270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082P08AtanShifted.lo = N3.frac (35384758441673431850239177527547466676081406430910238431259477993566213097811285797408751240728843231199375918668812033470922771475507652188660745893322367304722748071721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_50da0cd30011a0bd
  have hBridge24 : q11EdgeS002G010082P08AtanShifted.hi = N3.frac (35384758441917769290143150101447506931885328443335594925116480630401057692675052576455677314165503896021815424274987518969266091580575127749570438952409856537771309474007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_249fbdf9690be6bd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (35384758441917769290143150101447506931885328443335594925116480630401057692675052576455677314165503896021815424274987518969266091580575127749570438952409856537771309474007 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (368517532616614892016584120892298978435885193563010780596085080590870865336494549345429889575132196848374753109448734132994831555247900308339711298955914364714407117774633 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P08AtanShifted.hi) = N3.frac (368517532616614892016584120892298978435885193563010780596085080590870865336494549345429889575132196848374753109448734132994831555247900308339711298955914364714407117774633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (35384758441673431850239177527547466676081406430910238431259477993566213097811285797408751240728843231199375918668812033470922771475507652188660745893322367304722748071721 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (368517532616859229457773754389161156932261312578554154701301585886780851650128151326728928745484389786187539480540578151895637998666007887473882286318759941367998225260759 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P08AtanShifted.lo) = N3.frac (368517532616859229457773754389161156932261312578554154701301585886780851650128151326728928745484389786187539480540578151895637998666007887473882286318759941367998225260759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082P08AtanPositive.lo = N3.frac (368517532616614892016584120892298978435885193563010780596085080590870865336494549345429889575132196848374753109448734132994831555247900308339711298955914364714407117774633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d524429e858d2ba5
  have hBridge46 : q11EdgeS002G010082P08AtanPositive.hi = N3.frac (368517532616859229457773754389161156932261312578554154701301585886780851650128151326728928745484389786187539480540578151895637998666007887473882286318759941367998225260759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a5d0f7b8e66b0a7
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (368517532616614892016584120892298978435885193563010780596085080590870865336494549345429889575132196848374753109448734132994831555247900308339711298955914364714407117774633 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (368517532616614892016584120892298978435885193563010780596085080590870865336494549345429889575132196848374753109448734132994831555247900308339711298955914364714407117774633 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P08AtanShifted.hi) = q11EdgeS002G010082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (368517532616859229457773754389161156932261312578554154701301585886780851650128151326728928745484389786187539480540578151895637998666007887473882286318759941367998225260759 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (368517532616859229457773754389161156932261312578554154701301585886780851650128151326728928745484389786187539480540578151895637998666007887473882286318759941367998225260759 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P08AtanShifted.lo) = q11EdgeS002G010082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082P08AtanValue_exact : atanI q11EdgeS002G010082P08AtanArgument = q11EdgeS002G010082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082P08AtanArgument q11EdgeS002G010082P08AtanMagnitude q11EdgeS002G010082P08AtanPositive q11EdgeS002G010082P08AtanValue
    q11EdgeS002G010082P08AtanMagnitude_exact q11EdgeS002G010082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P08AtanArgument = N3.frac (9197055590402070271) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (0 : Int) * 1273685634000000000 ≤ (9197055590402070271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9197055590402070271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P08AtanPositive.lo = N3.frac (368517532616614892016584120892298978435885193563010780596085080590870865336494549345429889575132196848374753109448734132994831555247900308339711298955914364714407117774633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d524429e858d2ba5
  have hBridge10 : q11EdgeS002G010082P08AtanPositive.hi = N3.frac (368517532616859229457773754389161156932261312578554154701301585886780851650128151326728928745484389786187539480540578151895637998666007887473882286318759941367998225260759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9a5d0f7b8e66b0a7
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1575801616563 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (368517532616614892016584120892298978435885193563010780596085080590870865336494549345429889575132196848374753109448734132994831555247900308339711298955914364714407117774633 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 166203276727147624350398672460419161461744011472176247459793751102806960187890647954257798266831370895573650832979259933608998553564491609917386281214707423147272551006208 rfl
  have hInt13 : (368517532616614892016584120892298978435885193563010780596085080590870865336494549345429889575132196848374753109448734132994831555247900308339711298955914364714407117774633 : Int) * 1099511627776 < ((1575801616563 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 90928907865280023764040728163184360810156520342852096294173289347615659195215806643811574830302335784918973829628760781043260307187125874191122935553292576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS002G010082P08AtanPositive.lo) = N3.frac (1575801616563) 1099511627776 := root129_rdn_cert (1575801616563 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1575801616565 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (368517532616859229457773754389161156932261312578554154701301585886780851650128151326728928745484389786187539480540578151895637998666007887473882286318759941367998225260759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 177722949823756572267748138716786375103445387215075134513940317529547716512989462574912641435445948240422433789486642100709445380107949145444342594158048891136250147241983 rfl
  have hInt17 : (368517532616859229457773754389161156932261312578554154701301585886780851650128151326728928745484389786187539480540578151895637998666007887473882286318759941367998225260759 : Int) * 1099511627776 ≤ (1575801616565 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 79409234768671075846691261906817147168455144599953209240026722920874902870116992023156731661687758440070190873121378613942813480643668338664166622609951108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS002G010082P08AtanPositive.hi) = N3.frac (1575801616565) 1099511627776 := root129_rup_cert (1575801616565 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082P08AtanValue.lo = N3.frac (1575801616563) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G010082P08AtanValue.hi = N3.frac (1575801616565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1575801616563 : Int) * 1099511627776 = (1575801616563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082P08AtanPositive.lo) = q11EdgeS002G010082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1575801616565 : Int) * 1099511627776 = (1575801616565 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082P08AtanPositive.hi) = q11EdgeS002G010082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082P08 : EV := ⟨⟨((-826981147791 : Rat) / 1099511627776), ((-826981145679 : Rat) / 1099511627776)⟩, ⟨((316920106979 : Rat) / 2199023255552), ((158460055335 : Rat) / 1099511627776)⟩, ⟨((1575801616563 : Rat) / 1099511627776), ((1575801616565 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G010082P08AtU_exact : edge q11EdgeS002G010082P08U q11EdgeS002G010082Y = q11EdgeS002G010082P08 := by
  refine q11Edge082_exact q11EdgeS002G010082P08U q11EdgeS002G010082Y q11EdgeS002G010082P08LogArgument q11EdgeS002G010082P08AtanArgument q11EdgeS002G010082P08LogValue q11EdgeS002G010082P08AtanValue q11EdgeS002G010082P08
    q11EdgeS002G010082P08LogArgument_exact q11EdgeS002G010082P08AtanArgument_exact q11EdgeS002G010082P08LogValue_exact q11EdgeS002G010082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P08U = N3.frac (9197055590402070271) (8038669054133645000) := rfl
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
  have hInt18 : (0 : Int) * 8038669054133645000 ≤ (9197055590402070271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9197055590402070271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082P08LogValue.lo = N3.frac (316920106979) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G010082P08LogValue.hi = N3.frac (158460055335) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316920106979 : Int) * (2199023255552 : Int) = (316920106979 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.lo) = N3.frac (316920106979) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158460055335 : Int) * (1099511627776 : Int) = (158460055335 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.hi) = N3.frac (158460055335) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082P08AtanValue.lo = N3.frac (1575801616563) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G010082P08AtanValue.hi = N3.frac (1575801616565) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316920106979 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882103148573 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1882103148573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9197055590402070271 : Int) * (-1882103148573 : Int) * (17677220193726084550796247040000 : Int) = (-17309807284296647896066699373283 : Int) * 8038669054133645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.lo) - (1 : Rat))) = N3.frac (-17309807284296647896066699373283) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (1575801616563 : Int) * (13810328276348503555309568 : Int) = (3136056064141046181159375 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082P08AtanValue.lo) = N3.frac (3136056064141046181159375) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-17309807284296647896066699373283 : Int) * 13810328276348503555309568 + (3136056064141046181159375 : Int) * 17677220193726084550796247040000) * (17677220193726084550796247040000 : Int) = (-13295655522196108784182699373283 : Int) * 17677220193726084550796247040000 * 13810328276348503555309568 := rfl
  have hBridge57 : ((q11EdgeS002G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P08AtanValue.lo)) = N3.frac (-13295655522196108784182699373283) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158460055335 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941051572441 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.hi) - (1 : Rat)) = N3.frac (-941051572441) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9197055590402070271 : Int) * (-941051572441 : Int) * (8838610096863042275398123520000 : Int) = (-8654903625175157855946329001511 : Int) * 8038669054133645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.hi) - (1 : Rat))) = N3.frac (-8654903625175157855946329001511) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (1575801616565 : Int) * (13810328276348503555309568 : Int) = (3136056064145026448765625 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082P08AtanValue.hi) = N3.frac (3136056064145026448765625) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8654903625175157855946329001511 : Int) * 13810328276348503555309568 + (3136056064145026448765625 : Int) * 8838610096863042275398123520000) * (8838610096863042275398123520000 : Int) = (-6647827744122340928736329001511 : Int) * 8838610096863042275398123520000 * 13810328276348503555309568 := rfl
  have hBridge77 : ((q11EdgeS002G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P08AtanValue.hi)) = N3.frac (-6647827744122340928736329001511) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17677220193726084550796247040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-826981147791 : Int) * 17677220193726084550796247040000 ≤ (-13295655522196108784182699373283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3033911283900950418339913531392 rfl
  have hInt80 : (-13295655522196108784182699373283 : Int) * 1099511627776 < ((-826981147791 : Int)+1) * 17677220193726084550796247040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14643308909825134132456333508607 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P08AtanValue.lo))) = N3.frac (-826981147791) 1099511627776 := root129_rdn_cert (-826981147791 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8838610096863042275398123520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-826981145679 : Int)-1) * 8838610096863042275398123520000 < (-6647827744122340928736329001511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8205383916505551533718020030463 rfl
  have hInt84 : (-6647827744122340928736329001511 : Int) * 1099511627776 ≤ (-826981145679 : Int) * 8838610096863042275398123520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633226180357490741680103489536 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P08AtanValue.hi))) = N3.frac (-826981145679) 1099511627776 := root129_rup_cert (-826981145679 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082P08.g.lo = N3.frac (-826981147791) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-826981147791 : Int) * 1099511627776 = (-826981147791 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P08AtanValue.lo))) = q11EdgeS002G010082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082P08.g.hi = N3.frac (-826981145679) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-826981145679 : Int) * 1099511627776 = (-826981145679 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P08AtanValue.hi))) = q11EdgeS002G010082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082P08.l.lo = N3.frac (316920106979) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316920106979 : Int) * 2199023255552 = (316920106979 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.lo) = q11EdgeS002G010082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082P08.l.hi = N3.frac (158460055335) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158460055335 : Int) * 1099511627776 = (158460055335 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P08LogValue.hi) = q11EdgeS002G010082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082P08.a.lo = N3.frac (1575801616563) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1575801616563 : Int) * 1099511627776 = (1575801616563 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G010082P08AtanValue.lo = q11EdgeS002G010082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082P08.a.hi = N3.frac (1575801616565) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1575801616565 : Int) * 1099511627776 = (1575801616565 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G010082P08AtanValue.hi = q11EdgeS002G010082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082P08_exact : edge (q11EdgeS002G010082X - pinnedEdge 8) q11EdgeS002G010082Y = q11EdgeS002G010082P08 := by
  rw [q11EdgeS002G010082P08U_exact]
  exact q11EdgeS002G010082P08AtU_exact

end Li2Lean.P0.Q11Data
end
