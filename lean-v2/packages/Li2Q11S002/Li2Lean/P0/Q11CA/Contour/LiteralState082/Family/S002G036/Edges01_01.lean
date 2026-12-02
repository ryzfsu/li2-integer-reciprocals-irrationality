/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082P01U : Rat := ((5067960684411149529487 : Rat) / 2520067242172221002500)
def q11EdgeS002G036082P01LogArgument : Rat := ((25947312060425487555565098313813381482483169 : Rat) / 6350738905069503577598960283702105006250000)
def q11EdgeS002G036082P01AtanArgument : Rat := ((723994383487307075641 : Rat) / 73274234925000000000)
theorem q11EdgeS002G036082P01U_exact : q11EdgeS002G036082X - pinnedEdge 1 = q11EdgeS002G036082P01U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 32 - (12 : Int) * 5040134484344442005000) * (2520067242172221002500 : Int) = (5067960684411149529487 : Int) * 5040134484344442005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G036082X - pinnedEdge 1) = N3.frac (5067960684411149529487) (2520067242172221002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082P01U = N3.frac (5067960684411149529487) (2520067242172221002500) := rfl
  have hInt9 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5067960684411149529487 : Int) * 2520067242172221002500 = (5067960684411149529487 : Int) * 2520067242172221002500 := rfl
  have hBridge12 : (q11EdgeS002G036082X - pinnedEdge 1) = q11EdgeS002G036082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082P01LogArgument_exact : q11EdgeS002G036082P01U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082P01LogArgument := by
  have hBridge1 : q11EdgeS002G036082P01U = N3.frac (5067960684411149529487) (2520067242172221002500) := rfl
  have hInt2 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5067960684411149529487 : Int) * (5067960684411149529487 : Int) * (6350738905069503577598960283702105006250000 : Int) = (25684225498737127157539473313813381482483169 : Int) * 2520067242172221002500 * 2520067242172221002500 := rfl
  have hBridge6 : (q11EdgeS002G036082P01U * q11EdgeS002G036082P01U) = N3.frac (25684225498737127157539473313813381482483169) (6350738905069503577598960283702105006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01U ^ 2) = (q11EdgeS002G036082P01U * q11EdgeS002G036082P01U) := pow_two q11EdgeS002G036082P01U
  have hBridge8 : (q11EdgeS002G036082P01U ^ 2) = N3.frac (25684225498737127157539473313813381482483169) (6350738905069503577598960283702105006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25684225498737127157539473313813381482483169 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 6350738905069503577598960283702105006250000) * (6350738905069503577598960283702105006250000 : Int) = (25947312060425487555565098313813381482483169 : Int) * 6350738905069503577598960283702105006250000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082P01U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (25947312060425487555565098313813381482483169) (6350738905069503577598960283702105006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082P01LogArgument = N3.frac (25947312060425487555565098313813381482483169) (6350738905069503577598960283702105006250000) := rfl
  have hInt23 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25947312060425487555565098313813381482483169 : Int) * 6350738905069503577598960283702105006250000 = (25947312060425487555565098313813381482483169 : Int) * 6350738905069503577598960283702105006250000 := rfl
  have hBridge26 : ((q11EdgeS002G036082P01U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082P01AtanArgument_exact : q11EdgeS002G036082P01U / q11EdgeS002G036082Y = q11EdgeS002G036082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G036082P01U = N3.frac (5067960684411149529487) (2520067242172221002500) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73274234925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5067960684411149529487 : Int) * 1008026896868888401 * (73274234925000000000 : Int) = (723994383487307075641 : Int) * 2520067242172221002500 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082P01U / q11EdgeS002G036082Y) = N3.frac (723994383487307075641) (73274234925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082P01AtanArgument = N3.frac (723994383487307075641) (73274234925000000000) := rfl
  have hInt10 : (73274234925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73274234925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (723994383487307075641 : Int) * 73274234925000000000 = (723994383487307075641 : Int) * 73274234925000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082P01U / q11EdgeS002G036082Y) = q11EdgeS002G036082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082P01LogK : Int := 2
def q11EdgeS002G036082P01LogDown : Rat := ((1123072911137 : Rat) / 1099511627776)
def q11EdgeS002G036082P01LogUp : Rat := ((561536455569 : Rat) / 549755813888)
def q11EdgeS002G036082P01LogY : Rat := ((23561283361 : Rat) / 2222584538913)
theorem q11EdgeS002G036082P01LogK_exact : logRed q11EdgeS002G036082P01LogArgument = q11EdgeS002G036082P01LogK := by
  have hBridge1 : q11EdgeS002G036082P01LogArgument = N3.frac (25947312060425487555565098313813381482483169) (6350738905069503577598960283702105006250000) := rfl
  have hInt2 : (6350738905069503577598960283702105006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2948118110014647002909241815493626141405071 : Int) * 25947312060425487555565098313813381482483169 + (12045171709150064955598649725407411854351483 : Int) * 6350738905069503577598960283702105006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082P01LogArgument.num = (25947312060425487555565098313813381482483169 : Int) ∧ q11EdgeS002G036082P01LogArgument.den = (6350738905069503577598960283702105006250000 : Nat) := N3.canonical hInt2 (-2948118110014647002909241815493626141405071) (12045171709150064955598649725407411854351483) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25947312060425487555565098313813381482483169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25947312060425487555565098313813381482483169 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25947312060425487555565098313813381482483169 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6350738905069503577598960283702105006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6350738905069503577598960283702105006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6350738905069503577598960283702105006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25947312060425487555565098313813381482483169 : Int) * 1 * (25402955620278014310395841134808420025000000 : Int) = (25947312060425487555565098313813381482483169 : Int) * 6350738905069503577598960283702105006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082P01LogArgument / pow2z (2 : Int)) = N3.frac (25947312060425487555565098313813381482483169) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25947312060425487555565098313813381482483169 : Int) * 3 ≤ (4 : Int) * 25402955620278014310395841134808420025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23769886299835594574888069597793535652550493 rfl
  have hBridge42 : (q11EdgeS002G036082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt45 : (2 : Int) * 25402955620278014310395841134808420025000000 ≤ (25947312060425487555565098313813381482483169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27036024940720434045903612671823304397449507 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G036082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G036082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25947312060425487555565098313813381482483169 : Int) - (Nat.log2 6350738905069503577598960283702105006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G036082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G036082P01LogDown_exact : rdn (q11EdgeS002G036082P01LogArgument / pow2z q11EdgeS002G036082P01LogK) = q11EdgeS002G036082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G036082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P01LogArgument = N3.frac (25947312060425487555565098313813381482483169) (6350738905069503577598960283702105006250000) := rfl
  have hInt10 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25947312060425487555565098313813381482483169 : Int) * 1 * (25402955620278014310395841134808420025000000 : Int) = (25947312060425487555565098313813381482483169 : Int) * 6350738905069503577598960283702105006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P01LogArgument / pow2z q11EdgeS002G036082P01LogK) = N3.frac (25947312060425487555565098313813381482483169) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25402955620278014310395841134808420025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1123072911137 : Int) * 25402955620278014310395841134808420025000000 ≤ (25947312060425487555565098313813381482483169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20619212523809668467357999439728859287902144 rfl
  have hInt18 : (25947312060425487555565098313813381482483169 : Int) * 1099511627776 < ((1123072911137 : Int)+1) * 25402955620278014310395841134808420025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4783743096468345843037841695079560737097855 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082P01LogArgument / pow2z q11EdgeS002G036082P01LogK)) = N3.frac (1123072911137) 1099511627776 := root129_rdn_cert (1123072911137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P01LogDown = N3.frac (1123072911137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123072911137 : Int) * 1099511627776 = (1123072911137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082P01LogArgument / pow2z q11EdgeS002G036082P01LogK)) = q11EdgeS002G036082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P01LogUp_exact : rup (q11EdgeS002G036082P01LogArgument / pow2z q11EdgeS002G036082P01LogK) = q11EdgeS002G036082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G036082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P01LogArgument = N3.frac (25947312060425487555565098313813381482483169) (6350738905069503577598960283702105006250000) := rfl
  have hInt10 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25947312060425487555565098313813381482483169 : Int) * 1 * (25402955620278014310395841134808420025000000 : Int) = (25947312060425487555565098313813381482483169 : Int) * 6350738905069503577598960283702105006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P01LogArgument / pow2z q11EdgeS002G036082P01LogK) = N3.frac (25947312060425487555565098313813381482483169) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25402955620278014310395841134808420025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1123072911138 : Int)-1) * 25402955620278014310395841134808420025000000 < (25947312060425487555565098313813381482483169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20619212523809668467357999439728859287902143 rfl
  have hInt18 : (25947312060425487555565098313813381482483169 : Int) * 1099511627776 ≤ (1123072911138 : Int) * 25402955620278014310395841134808420025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4783743096468345843037841695079560737097856 rfl
  have hBridge19 : (rup (q11EdgeS002G036082P01LogArgument / pow2z q11EdgeS002G036082P01LogK)) = N3.frac (1123072911138) 1099511627776 := root129_rup_cert (1123072911138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P01LogUp = N3.frac (561536455569) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1123072911138 : Int) * 549755813888 = (561536455569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082P01LogArgument / pow2z q11EdgeS002G036082P01LogK)) = q11EdgeS002G036082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P01LogY_exact : logCoordinate q11EdgeS002G036082P01LogDown = q11EdgeS002G036082P01LogY := by
  have hBridge1 : q11EdgeS002G036082P01LogDown = N3.frac (1123072911137) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1123072911137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (23561283361 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082P01LogDown - (1 : Rat)) = N3.frac (23561283361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1123072911137 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2222584538913 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082P01LogDown + (1 : Rat)) = N3.frac (2222584538913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23561283361 : Int) * 1099511627776 * (2222584538913 : Int) = (23561283361 : Int) * 1099511627776 * (2222584538913 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082P01LogDown - (1 : Rat)) / (q11EdgeS002G036082P01LogDown + (1 : Rat))) = N3.frac (23561283361) (2222584538913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082P01LogDown = ((q11EdgeS002G036082P01LogDown - (1 : Rat)) / (q11EdgeS002G036082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082P01LogDown = N3.frac (23561283361) (2222584538913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt23 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23561283361 : Int) * 2222584538913 = (23561283361 : Int) * 2222584538913 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082P01LogDown = q11EdgeS002G036082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082P01LogH0 : Rat := ((14708526343399326711786852269398616480486456573886877244424228638475736312651570109699077709394971022313473119306671019236924 : Rat) / 14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245)
def q11EdgeS002G036082P01LogH1 : Rat := ((992531606322723780905730092359964851366762148998170223767527760803965656844580403901261868646418999 : Rat) / 2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605)
def q11EdgeS002G036082P01LogH2 : Rat := ((120554824724631481024406858865593478661475226717707996409695500535932079584 : Rat) / 602725738598082415425760257288834990895874582335795924695238082439688815045)
def q11EdgeS002G036082P01LogH3 : Rat := ((24404567589803319616020851768678648899229100489605 : Rat) / 170817041473075329303938659828977223073230075752327)
def q11EdgeS002G036082P01LogH4 : Rat := ((548926248135644413561052 : Rat) / 4939882032615112811221569)
def q11EdgeS002G036082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P01LogP1 : Rat := ((555134073617335456321 : Rat) / 4939882032615112811221569)
def q11EdgeS002G036082P01LogP2 : Rat := ((308173839690977221930683716497057298855041 : Rat) / 24402434496153618471991237118425317581890010821761)
def q11EdgeS002G036082P01LogP3 : Rat := ((171077799009947884512429500140784231583012210154353406566164161 : Rat) / 120545147719616483085152051457766998179174916467159184939047616487937763009)
def q11EdgeS002G036082P01LogP4 : Rat := ((94971115469880127765317106842416897958605773178818348215852164769781543009531111681 : Rat) / 595478809339068103416307147571692136423180647363690716312532418380229136710938540623133690511141121)
def q11EdgeS002G036082P01LogP5 : Rat := ((52721702206776901054033704663178879877617155405868775326489143121916507635134452612963783194836548385601 : Rat) / 2941595071057102964125960371601865789940625960644194327253315438675331415202379181194977891052674316950677022428864158038849)
def q11EdgeS002G036082P01LogP6 : Rat := ((29267613314088125374284214459783747659997032430832332617135795189173047377448392358658485442451113573391189531506589200833921 : Rat) / 14531132638744158992093217848499102762312237682289562461277761144881481801051835632429541671016056566298974757841292939816691770032133658227048734081)
theorem q11EdgeS002G036082P01LogH6_exact : hsum (q11EdgeS002G036082P01LogY ^ 2) 6 0 = q11EdgeS002G036082P01LogH6 := by
  have hBridge1 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt2 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge6 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge8 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082P01LogH5_exact : hsum (q11EdgeS002G036082P01LogY ^ 2) 5 1 = q11EdgeS002G036082P01LogH5 := by
  have hBridge1 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt2 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge6 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge8 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (555134073617335456321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4939882032615112811221569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH6)) = q11EdgeS002G036082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P01LogY ^ 2) 5 0 q11EdgeS002G036082P01LogH6 q11EdgeS002G036082P01LogH5 q11EdgeS002G036082P01LogH6_exact hBridge32
theorem q11EdgeS002G036082P01LogH4_exact : hsum (q11EdgeS002G036082P01LogY ^ 2) 4 2 = q11EdgeS002G036082P01LogH4 := by
  have hBridge1 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt2 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge6 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge8 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P01LogH4 = N3.frac (548926248135644413561052) (4939882032615112811221569) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (555134073617335456321 : Int) * (1 : Int) * (4939882032615112811221569 : Int) = (50466733965212314211 : Int) * 4939882032615112811221569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH5) = N3.frac (50466733965212314211) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4939882032615112811221569 + (50466733965212314211 : Int) * 9) * (4939882032615112811221569 : Int) = (548926248135644413561052 : Int) * 9 * 4939882032615112811221569 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH5)) = N3.frac (548926248135644413561052) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (548926248135644413561052 : Int) * 4939882032615112811221569 = (548926248135644413561052 : Int) * 4939882032615112811221569 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH5)) = q11EdgeS002G036082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P01LogY ^ 2) 4 1 q11EdgeS002G036082P01LogH5 q11EdgeS002G036082P01LogH4 q11EdgeS002G036082P01LogH5_exact hBridge32
theorem q11EdgeS002G036082P01LogH3_exact : hsum (q11EdgeS002G036082P01LogY ^ 2) 3 3 = q11EdgeS002G036082P01LogH3 := by
  have hBridge1 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt2 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge6 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge8 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P01LogH3 = N3.frac (24404567589803319616020851768678648899229100489605) (170817041473075329303938659828977223073230075752327) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P01LogH4 = N3.frac (548926248135644413561052) (4939882032615112811221569) := rfl
  have hInt19 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24402434496153618471991237118425317581890010821761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (555134073617335456321 : Int) * (548926248135644413561052 : Int) * (24402434496153618471991237118425317581890010821761 : Int) = (304727664243020575659235750475902477012809692 : Int) * 4939882032615112811221569 * 4939882032615112811221569 := rfl
  have hBridge23 : ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH4) = N3.frac (304727664243020575659235750475902477012809692) (24402434496153618471991237118425317581890010821761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24402434496153618471991237118425317581890010821761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170817041473075329303938659828977223073230075752327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24402434496153618471991237118425317581890010821761 + (304727664243020575659235750475902477012809692 : Int) * 7) * (170817041473075329303938659828977223073230075752327 : Int) = (24404567589803319616020851768678648899229100489605 : Int) * 7 * 24402434496153618471991237118425317581890010821761 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH4)) = N3.frac (24404567589803319616020851768678648899229100489605) (170817041473075329303938659828977223073230075752327) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170817041473075329303938659828977223073230075752327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170817041473075329303938659828977223073230075752327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24404567589803319616020851768678648899229100489605 : Int) * 170817041473075329303938659828977223073230075752327 = (24404567589803319616020851768678648899229100489605 : Int) * 170817041473075329303938659828977223073230075752327 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH4)) = q11EdgeS002G036082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P01LogY ^ 2) 3 2 q11EdgeS002G036082P01LogH4 q11EdgeS002G036082P01LogH3 q11EdgeS002G036082P01LogH4_exact hBridge32
theorem q11EdgeS002G036082P01LogH2_exact : hsum (q11EdgeS002G036082P01LogY ^ 2) 2 4 = q11EdgeS002G036082P01LogH2 := by
  have hBridge1 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt2 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge6 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge8 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P01LogH2 = N3.frac (120554824724631481024406858865593478661475226717707996409695500535932079584) (602725738598082415425760257288834990895874582335795924695238082439688815045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P01LogH3 = N3.frac (24404567589803319616020851768678648899229100489605) (170817041473075329303938659828977223073230075752327) := rfl
  have hInt19 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170817041473075329303938659828977223073230075752327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (120545147719616483085152051457766998179174916467159184939047616487937763009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (555134073617335456321 : Int) * (24404567589803319616020851768678648899229100489605 : Int) * (120545147719616483085152051457766998179174916467159184939047616487937763009 : Int) = (1935401002999587850961481565296096460062050109762294129576809598863315 : Int) * 4939882032615112811221569 * 170817041473075329303938659828977223073230075752327 := rfl
  have hBridge23 : ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH3) = N3.frac (1935401002999587850961481565296096460062050109762294129576809598863315) (120545147719616483085152051457766998179174916467159184939047616487937763009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120545147719616483085152051457766998179174916467159184939047616487937763009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (602725738598082415425760257288834990895874582335795924695238082439688815045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 120545147719616483085152051457766998179174916467159184939047616487937763009 + (1935401002999587850961481565296096460062050109762294129576809598863315 : Int) * 5) * (602725738598082415425760257288834990895874582335795924695238082439688815045 : Int) = (120554824724631481024406858865593478661475226717707996409695500535932079584 : Int) * 5 * 120545147719616483085152051457766998179174916467159184939047616487937763009 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH3)) = N3.frac (120554824724631481024406858865593478661475226717707996409695500535932079584) (602725738598082415425760257288834990895874582335795924695238082439688815045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (602725738598082415425760257288834990895874582335795924695238082439688815045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (602725738598082415425760257288834990895874582335795924695238082439688815045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120554824724631481024406858865593478661475226717707996409695500535932079584 : Int) * 602725738598082415425760257288834990895874582335795924695238082439688815045 = (120554824724631481024406858865593478661475226717707996409695500535932079584 : Int) * 602725738598082415425760257288834990895874582335795924695238082439688815045 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH3)) = q11EdgeS002G036082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P01LogY ^ 2) 2 3 q11EdgeS002G036082P01LogH3 q11EdgeS002G036082P01LogH2 q11EdgeS002G036082P01LogH3_exact hBridge32
theorem q11EdgeS002G036082P01LogH1_exact : hsum (q11EdgeS002G036082P01LogY ^ 2) 1 5 = q11EdgeS002G036082P01LogH1 := by
  have hBridge1 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt2 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge6 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge8 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P01LogH1 = N3.frac (992531606322723780905730092359964851366762148998170223767527760803965656844580403901261868646418999) (2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P01LogH2 = N3.frac (120554824724631481024406858865593478661475226717707996409695500535932079584) (602725738598082415425760257288834990895874582335795924695238082439688815045) := rfl
  have hInt19 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (602725738598082415425760257288834990895874582335795924695238082439688815045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (555134073617335456321 : Int) * (120554824724631481024406858865593478661475226717707996409695500535932079584 : Int) * (2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 : Int) = (66924090943608545218179740477957328127736725352363246640396836917095659682836196039051127850464 : Int) * 4939882032615112811221569 * 602725738598082415425760257288834990895874582335795924695238082439688815045 := rfl
  have hBridge23 : ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH2) = N3.frac (66924090943608545218179740477957328127736725352363246640396836917095659682836196039051127850464) (2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 + (66924090943608545218179740477957328127736725352363246640396836917095659682836196039051127850464 : Int) * 3) * (2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 : Int) = (992531606322723780905730092359964851366762148998170223767527760803965656844580403901261868646418999 : Int) * 3 * 2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH2)) = N3.frac (992531606322723780905730092359964851366762148998170223767527760803965656844580403901261868646418999) (2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (992531606322723780905730092359964851366762148998170223767527760803965656844580403901261868646418999 : Int) * 2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 = (992531606322723780905730092359964851366762148998170223767527760803965656844580403901261868646418999 : Int) * 2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH2)) = q11EdgeS002G036082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P01LogY ^ 2) 1 4 q11EdgeS002G036082P01LogH2 q11EdgeS002G036082P01LogH1 q11EdgeS002G036082P01LogH2_exact hBridge32
theorem q11EdgeS002G036082P01LogH0_exact : hsum (q11EdgeS002G036082P01LogY ^ 2) 0 6 = q11EdgeS002G036082P01LogH0 := by
  have hBridge1 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt2 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge6 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge8 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P01LogH0 = N3.frac (14708526343399326711786852269398616480486456573886877244424228638475736312651570109699077709394971022313473119306671019236924) (14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P01LogH1 = N3.frac (992531606322723780905730092359964851366762148998170223767527760803965656844580403901261868646418999) (2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605) := rfl
  have hInt19 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (555134073617335456321 : Int) * (992531606322723780905730092359964851366762148998170223767527760803965656844580403901261868646418999 : Int) * (14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 : Int) = (550988113811891157050411389287530783326770665905608157651445099079236639674203724188254131599437560088007162350229042679 : Int) * 4939882032615112811221569 * 2977394046695340517081535737858460682115903236818453581562662091901145683554692703115668452555705605 := rfl
  have hBridge23 : ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH1) = N3.frac (550988113811891157050411389287530783326770665905608157651445099079236639674203724188254131599437560088007162350229042679) (14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 + (550988113811891157050411389287530783326770665905608157651445099079236639674203724188254131599437560088007162350229042679 : Int) * 1) * (14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 : Int) = (14708526343399326711786852269398616480486456573886877244424228638475736312651570109699077709394971022313473119306671019236924 : Int) * 1 * 14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH1)) = N3.frac (14708526343399326711786852269398616480486456573886877244424228638475736312651570109699077709394971022313473119306671019236924) (14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14708526343399326711786852269398616480486456573886877244424228638475736312651570109699077709394971022313473119306671019236924 : Int) * 14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 = (14708526343399326711786852269398616480486456573886877244424228638475736312651570109699077709394971022313473119306671019236924 : Int) * 14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P01LogY ^ 2) * q11EdgeS002G036082P01LogH1)) = q11EdgeS002G036082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P01LogY ^ 2) 0 5 q11EdgeS002G036082P01LogH1 q11EdgeS002G036082P01LogH0 q11EdgeS002G036082P01LogH1_exact hBridge32
theorem q11EdgeS002G036082P01LogP0_exact : (q11EdgeS002G036082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P01LogP0 := by
  have hBridge1 : q11EdgeS002G036082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082P01LogP1_exact : (q11EdgeS002G036082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P01LogP1 := by
  have hBridge1 : q11EdgeS002G036082P01LogP1 = N3.frac (555134073617335456321) (4939882032615112811221569) := rfl
  have hBridge2 : q11EdgeS002G036082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt4 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge8 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge10 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (555134073617335456321 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 1 * 4939882032615112811221569 := rfl
  have hBridge15 : (q11EdgeS002G036082P01LogP0 * (q11EdgeS002G036082P01LogY ^ 2)) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (555134073617335456321 : Int) * 4939882032615112811221569 = (555134073617335456321 : Int) * 4939882032615112811221569 := rfl
  have hBridge19 : (q11EdgeS002G036082P01LogP0 * (q11EdgeS002G036082P01LogY ^ 2)) = q11EdgeS002G036082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P01LogY ^ 2) 0 q11EdgeS002G036082P01LogP0 q11EdgeS002G036082P01LogP1 q11EdgeS002G036082P01LogP0_exact hBridge19
theorem q11EdgeS002G036082P01LogP2_exact : (q11EdgeS002G036082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P01LogP2 := by
  have hBridge1 : q11EdgeS002G036082P01LogP2 = N3.frac (308173839690977221930683716497057298855041) (24402434496153618471991237118425317581890010821761) := rfl
  have hBridge2 : q11EdgeS002G036082P01LogP1 = N3.frac (555134073617335456321) (4939882032615112811221569) := rfl
  have hBridge3 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt4 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge8 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge10 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge9.trans hBridge8
  have hInt11 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24402434496153618471991237118425317581890010821761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (555134073617335456321 : Int) * (555134073617335456321 : Int) * (24402434496153618471991237118425317581890010821761 : Int) = (308173839690977221930683716497057298855041 : Int) * 4939882032615112811221569 * 4939882032615112811221569 := rfl
  have hBridge15 : (q11EdgeS002G036082P01LogP1 * (q11EdgeS002G036082P01LogY ^ 2)) = N3.frac (308173839690977221930683716497057298855041) (24402434496153618471991237118425317581890010821761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24402434496153618471991237118425317581890010821761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24402434496153618471991237118425317581890010821761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (308173839690977221930683716497057298855041 : Int) * 24402434496153618471991237118425317581890010821761 = (308173839690977221930683716497057298855041 : Int) * 24402434496153618471991237118425317581890010821761 := rfl
  have hBridge19 : (q11EdgeS002G036082P01LogP1 * (q11EdgeS002G036082P01LogY ^ 2)) = q11EdgeS002G036082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P01LogY ^ 2) 1 q11EdgeS002G036082P01LogP1 q11EdgeS002G036082P01LogP2 q11EdgeS002G036082P01LogP1_exact hBridge19
theorem q11EdgeS002G036082P01LogP3_exact : (q11EdgeS002G036082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P01LogP3 := by
  have hBridge1 : q11EdgeS002G036082P01LogP3 = N3.frac (171077799009947884512429500140784231583012210154353406566164161) (120545147719616483085152051457766998179174916467159184939047616487937763009) := rfl
  have hBridge2 : q11EdgeS002G036082P01LogP2 = N3.frac (308173839690977221930683716497057298855041) (24402434496153618471991237118425317581890010821761) := rfl
  have hBridge3 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt4 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge8 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge10 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge9.trans hBridge8
  have hInt11 : (24402434496153618471991237118425317581890010821761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120545147719616483085152051457766998179174916467159184939047616487937763009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (308173839690977221930683716497057298855041 : Int) * (555134073617335456321 : Int) * (120545147719616483085152051457766998179174916467159184939047616487937763009 : Int) = (171077799009947884512429500140784231583012210154353406566164161 : Int) * 24402434496153618471991237118425317581890010821761 * 4939882032615112811221569 := rfl
  have hBridge15 : (q11EdgeS002G036082P01LogP2 * (q11EdgeS002G036082P01LogY ^ 2)) = N3.frac (171077799009947884512429500140784231583012210154353406566164161) (120545147719616483085152051457766998179174916467159184939047616487937763009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120545147719616483085152051457766998179174916467159184939047616487937763009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120545147719616483085152051457766998179174916467159184939047616487937763009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171077799009947884512429500140784231583012210154353406566164161 : Int) * 120545147719616483085152051457766998179174916467159184939047616487937763009 = (171077799009947884512429500140784231583012210154353406566164161 : Int) * 120545147719616483085152051457766998179174916467159184939047616487937763009 := rfl
  have hBridge19 : (q11EdgeS002G036082P01LogP2 * (q11EdgeS002G036082P01LogY ^ 2)) = q11EdgeS002G036082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P01LogY ^ 2) 2 q11EdgeS002G036082P01LogP2 q11EdgeS002G036082P01LogP3 q11EdgeS002G036082P01LogP2_exact hBridge19
theorem q11EdgeS002G036082P01LogP4_exact : (q11EdgeS002G036082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P01LogP4 := by
  have hBridge1 : q11EdgeS002G036082P01LogP4 = N3.frac (94971115469880127765317106842416897958605773178818348215852164769781543009531111681) (595478809339068103416307147571692136423180647363690716312532418380229136710938540623133690511141121) := rfl
  have hBridge2 : q11EdgeS002G036082P01LogP3 = N3.frac (171077799009947884512429500140784231583012210154353406566164161) (120545147719616483085152051457766998179174916467159184939047616487937763009) := rfl
  have hBridge3 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt4 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge8 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge10 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge9.trans hBridge8
  have hInt11 : (120545147719616483085152051457766998179174916467159184939047616487937763009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595478809339068103416307147571692136423180647363690716312532418380229136710938540623133690511141121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171077799009947884512429500140784231583012210154353406566164161 : Int) * (555134073617335456321 : Int) * (595478809339068103416307147571692136423180647363690716312532418380229136710938540623133690511141121 : Int) = (94971115469880127765317106842416897958605773178818348215852164769781543009531111681 : Int) * 120545147719616483085152051457766998179174916467159184939047616487937763009 * 4939882032615112811221569 := rfl
  have hBridge15 : (q11EdgeS002G036082P01LogP3 * (q11EdgeS002G036082P01LogY ^ 2)) = N3.frac (94971115469880127765317106842416897958605773178818348215852164769781543009531111681) (595478809339068103416307147571692136423180647363690716312532418380229136710938540623133690511141121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595478809339068103416307147571692136423180647363690716312532418380229136710938540623133690511141121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595478809339068103416307147571692136423180647363690716312532418380229136710938540623133690511141121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94971115469880127765317106842416897958605773178818348215852164769781543009531111681 : Int) * 595478809339068103416307147571692136423180647363690716312532418380229136710938540623133690511141121 = (94971115469880127765317106842416897958605773178818348215852164769781543009531111681 : Int) * 595478809339068103416307147571692136423180647363690716312532418380229136710938540623133690511141121 := rfl
  have hBridge19 : (q11EdgeS002G036082P01LogP3 * (q11EdgeS002G036082P01LogY ^ 2)) = q11EdgeS002G036082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P01LogY ^ 2) 3 q11EdgeS002G036082P01LogP3 q11EdgeS002G036082P01LogP4 q11EdgeS002G036082P01LogP3_exact hBridge19
theorem q11EdgeS002G036082P01LogP5_exact : (q11EdgeS002G036082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P01LogP5 := by
  have hBridge1 : q11EdgeS002G036082P01LogP5 = N3.frac (52721702206776901054033704663178879877617155405868775326489143121916507635134452612963783194836548385601) (2941595071057102964125960371601865789940625960644194327253315438675331415202379181194977891052674316950677022428864158038849) := rfl
  have hBridge2 : q11EdgeS002G036082P01LogP4 = N3.frac (94971115469880127765317106842416897958605773178818348215852164769781543009531111681) (595478809339068103416307147571692136423180647363690716312532418380229136710938540623133690511141121) := rfl
  have hBridge3 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt4 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge8 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge10 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge9.trans hBridge8
  have hInt11 : (595478809339068103416307147571692136423180647363690716312532418380229136710938540623133690511141121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2941595071057102964125960371601865789940625960644194327253315438675331415202379181194977891052674316950677022428864158038849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94971115469880127765317106842416897958605773178818348215852164769781543009531111681 : Int) * (555134073617335456321 : Int) * (2941595071057102964125960371601865789940625960644194327253315438675331415202379181194977891052674316950677022428864158038849 : Int) = (52721702206776901054033704663178879877617155405868775326489143121916507635134452612963783194836548385601 : Int) * 595478809339068103416307147571692136423180647363690716312532418380229136710938540623133690511141121 * 4939882032615112811221569 := rfl
  have hBridge15 : (q11EdgeS002G036082P01LogP4 * (q11EdgeS002G036082P01LogY ^ 2)) = N3.frac (52721702206776901054033704663178879877617155405868775326489143121916507635134452612963783194836548385601) (2941595071057102964125960371601865789940625960644194327253315438675331415202379181194977891052674316950677022428864158038849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2941595071057102964125960371601865789940625960644194327253315438675331415202379181194977891052674316950677022428864158038849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2941595071057102964125960371601865789940625960644194327253315438675331415202379181194977891052674316950677022428864158038849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52721702206776901054033704663178879877617155405868775326489143121916507635134452612963783194836548385601 : Int) * 2941595071057102964125960371601865789940625960644194327253315438675331415202379181194977891052674316950677022428864158038849 = (52721702206776901054033704663178879877617155405868775326489143121916507635134452612963783194836548385601 : Int) * 2941595071057102964125960371601865789940625960644194327253315438675331415202379181194977891052674316950677022428864158038849 := rfl
  have hBridge19 : (q11EdgeS002G036082P01LogP4 * (q11EdgeS002G036082P01LogY ^ 2)) = q11EdgeS002G036082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P01LogY ^ 2) 4 q11EdgeS002G036082P01LogP4 q11EdgeS002G036082P01LogP5 q11EdgeS002G036082P01LogP4_exact hBridge19
theorem q11EdgeS002G036082P01LogP6_exact : (q11EdgeS002G036082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P01LogP6 := by
  have hBridge1 : q11EdgeS002G036082P01LogP6 = N3.frac (29267613314088125374284214459783747659997032430832332617135795189173047377448392358658485442451113573391189531506589200833921) (14531132638744158992093217848499102762312237682289562461277761144881481801051835632429541671016056566298974757841292939816691770032133658227048734081) := rfl
  have hBridge2 : q11EdgeS002G036082P01LogP5 = N3.frac (52721702206776901054033704663178879877617155405868775326489143121916507635134452612963783194836548385601) (2941595071057102964125960371601865789940625960644194327253315438675331415202379181194977891052674316950677022428864158038849) := rfl
  have hBridge3 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hInt4 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge8 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge10 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge9.trans hBridge8
  have hInt11 : (2941595071057102964125960371601865789940625960644194327253315438675331415202379181194977891052674316950677022428864158038849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14531132638744158992093217848499102762312237682289562461277761144881481801051835632429541671016056566298974757841292939816691770032133658227048734081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52721702206776901054033704663178879877617155405868775326489143121916507635134452612963783194836548385601 : Int) * (555134073617335456321 : Int) * (14531132638744158992093217848499102762312237682289562461277761144881481801051835632429541671016056566298974757841292939816691770032133658227048734081 : Int) = (29267613314088125374284214459783747659997032430832332617135795189173047377448392358658485442451113573391189531506589200833921 : Int) * 2941595071057102964125960371601865789940625960644194327253315438675331415202379181194977891052674316950677022428864158038849 * 4939882032615112811221569 := rfl
  have hBridge15 : (q11EdgeS002G036082P01LogP5 * (q11EdgeS002G036082P01LogY ^ 2)) = N3.frac (29267613314088125374284214459783747659997032430832332617135795189173047377448392358658485442451113573391189531506589200833921) (14531132638744158992093217848499102762312237682289562461277761144881481801051835632429541671016056566298974757841292939816691770032133658227048734081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14531132638744158992093217848499102762312237682289562461277761144881481801051835632429541671016056566298974757841292939816691770032133658227048734081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14531132638744158992093217848499102762312237682289562461277761144881481801051835632429541671016056566298974757841292939816691770032133658227048734081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29267613314088125374284214459783747659997032430832332617135795189173047377448392358658485442451113573391189531506589200833921 : Int) * 14531132638744158992093217848499102762312237682289562461277761144881481801051835632429541671016056566298974757841292939816691770032133658227048734081 = (29267613314088125374284214459783747659997032430832332617135795189173047377448392358658485442451113573391189531506589200833921 : Int) * 14531132638744158992093217848499102762312237682289562461277761144881481801051835632429541671016056566298974757841292939816691770032133658227048734081 := rfl
  have hBridge19 : (q11EdgeS002G036082P01LogP5 * (q11EdgeS002G036082P01LogY ^ 2)) = q11EdgeS002G036082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P01LogY ^ 2) 5 q11EdgeS002G036082P01LogP5 q11EdgeS002G036082P01LogP6 q11EdgeS002G036082P01LogP5_exact hBridge19
def q11EdgeS002G036082P01LogPositive : QI := ⟨((1547559156615 : Rat) / 1099511627776), ((1547559156617 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082P01LogPositive_exact : logPos q11EdgeS002G036082P01LogArgument q11EdgeS002G036082P01LogK = q11EdgeS002G036082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082P01LogArgument q11EdgeS002G036082P01LogK q11EdgeS002G036082P01LogDown q11EdgeS002G036082P01LogUp q11EdgeS002G036082P01LogY q11EdgeS002G036082P01LogH0 q11EdgeS002G036082P01LogP6 q11EdgeS002G036082P01LogPositive
    q11EdgeS002G036082P01LogDown_exact q11EdgeS002G036082P01LogUp_exact q11EdgeS002G036082P01LogY_exact q11EdgeS002G036082P01LogH0_exact q11EdgeS002G036082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P01LogDown = N3.frac (1123072911137) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082P01LogUp = N3.frac (561536455569) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G036082P01LogY = N3.frac (23561283361) (2222584538913) := rfl
  have hBridge7 : q11EdgeS002G036082P01LogH0 = N3.frac (14708526343399326711786852269398616480486456573886877244424228638475736312651570109699077709394971022313473119306671019236924) (14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245) := rfl
  have hBridge8 : q11EdgeS002G036082P01LogP6 = N3.frac (29267613314088125374284214459783747659997032430832332617135795189173047377448392358658485442451113573391189531506589200833921) (14531132638744158992093217848499102762312237682289562461277761144881481801051835632429541671016056566298974757841292939816691770032133658227048734081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1123072911137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123072911136 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2222584538913 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2222584538912 rfl
  have hInt15 : (0 : Int) * 2222584538913 ≤ (23561283361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23561283361 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G036082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23561283361 : Int) * (14708526343399326711786852269398616480486456573886877244424228638475736312651570109699077709394971022313473119306671019236924 : Int) * (32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685 : Int) = (346551756999564728633026404953546711958105930460169947915302108244978050385500932616177824351413724125111593932041035741847848358021564 : Int) * 2222584538913 * 14707975355285514820629801858009328949703129803220971636266577193376657076011895905974889455263371584753385112144320790194245 := rfl
  have hBridge21 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogH0) = N3.frac (346551756999564728633026404953546711958105930460169947915302108244978050385500932616177824351413724125111593932041035741847848358021564) (32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (346551756999564728633026404953546711958105930460169947915302108244978050385500932616177824351413724125111593932041035741847848358021564 : Int) * (32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685 : Int) = (693103513999129457266052809907093423916211860920339895830604216489956100771001865232355648702827448250223187864082071483695696716043128 : Int) * 1 * 32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogH0)) = N3.frac (693103513999129457266052809907093423916211860920339895830604216489956100771001865232355648702827448250223187864082071483695696716043128) (32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14531132638744158992093217848499102762312237682289562461277761144881481801051835632429541671016056566298974757841292939816691770032133658227048734081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32296670735766831612813467404520840202067949422828810969151546171017355218822994897515676624835141619627132827061315899874244136437911617964153039702199733793953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23561283361 : Int) * (29267613314088125374284214459783747659997032430832332617135795189173047377448392358658485442451113573391189531506589200833921 : Int) * (32296670735766831612813467404520840202067949422828810969151546171017355218822994897515676624835141619627132827061315899874244136437911617964153039702199733793953 : Int) = (689582530593406615268804559436258417399710765521947221872939194668166768523939493516259717336684145292663086252683585399470550181688481 : Int) * 2222584538913 * 14531132638744158992093217848499102762312237682289562461277761144881481801051835632429541671016056566298974757841292939816691770032133658227048734081 := rfl
  have hBridge31 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogP6) = N3.frac (689582530593406615268804559436258417399710765521947221872939194668166768523939493516259717336684145292663086252683585399470550181688481) (32296670735766831612813467404520840202067949422828810969151546171017355218822994897515676624835141619627132827061315899874244136437911617964153039702199733793953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2222584538913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (23561283361 : Int) * (23561283361 : Int) * (4939882032615112811221569 : Int) = (555134073617335456321 : Int) * 2222584538913 * 2222584538913 := rfl
  have hBridge36 : (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) = N3.frac (555134073617335456321) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G036082P01LogY ^ 2) = (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogY) := pow_two q11EdgeS002G036082P01LogY
  have hBridge38 : (q11EdgeS002G036082P01LogY ^ 2) = N3.frac (555134073617335456321) (4939882032615112811221569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4939882032615112811221569 - (555134073617335456321 : Int) * 1) * (4939882032615112811221569 : Int) = (4939326898541495475765248 : Int) * 1 * 4939882032615112811221569 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G036082P01LogY ^ 2)) = N3.frac (4939326898541495475765248) (4939882032615112811221569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32296670735766831612813467404520840202067949422828810969151546171017355218822994897515676624835141619627132827061315899874244136437911617964153039702199733793953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4939882032615112811221569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32293041300433872326508179269442964132276511169274533135814913733347431086978360782731908077155406854806318759897263889228638937277588680511439363866789440126976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4939326898541495475765248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (689582530593406615268804559436258417399710765521947221872939194668166768523939493516259717336684145292663086252683585399470550181688481 : Int) * 4939882032615112811221569 * (32293041300433872326508179269442964132276511169274533135814913733347431086978360782731908077155406854806318759897263889228638937277588680511439363866789440126976 : Int) = (689582530593406615268804559436258417399710765521947221872939194668166768523939493516259717336684145292663086252683585399470550181688481 : Int) * 32296670735766831612813467404520840202067949422828810969151546171017355218822994897515676624835141619627132827061315899874244136437911617964153039702199733793953 * (4939326898541495475765248 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogP6) / ((1 : Rat) - (q11EdgeS002G036082P01LogY ^ 2))) = N3.frac (689582530593406615268804559436258417399710765521947221872939194668166768523939493516259717336684145292663086252683585399470550181688481) (32293041300433872326508179269442964132276511169274533135814913733347431086978360782731908077155406854806318759897263889228638937277588680511439363866789440126976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32293041300433872326508179269442964132276511169274533135814913733347431086978360782731908077155406854806318759897263889228638937277588680511439363866789440126976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16146520650216936163254089634721482066138255584637266567907456866673715543489180391365954038577703427403159379948631944614319468638794340255719681933394720063488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (689582530593406615268804559436258417399710765521947221872939194668166768523939493516259717336684145292663086252683585399470550181688481 : Int) * (16146520650216936163254089634721482066138255584637266567907456866673715543489180391365954038577703427403159379948631944614319468638794340255719681933394720063488 : Int) = (689582530593406615268804559436258417399710765521947221872939194668166768523939493516259717336684145292663086252683585399470550181688481 : Int) * 1 * 32293041300433872326508179269442964132276511169274533135814913733347431086978360782731908077155406854806318759897263889228638937277588680511439363866789440126976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogP6) / ((1 : Rat) - (q11EdgeS002G036082P01LogY ^ 2)))) = N3.frac (689582530593406615268804559436258417399710765521947221872939194668166768523939493516259717336684145292663086252683585399470550181688481) (16146520650216936163254089634721482066138255584637266567907456866673715543489180391365954038577703427403159379948631944614319468638794340255719681933394720063488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G036082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G036082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G036082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G036082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((561536455569 : Int) * 1099511627776 - (1123072911137 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G036082P01LogUp - q11EdgeS002G036082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1123072911137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1123072911137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1123072911137 : Int) = (1 : Int) * 1099511627776 * (1123072911137 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G036082P01LogUp - q11EdgeS002G036082P01LogDown) / q11EdgeS002G036082P01LogDown) = N3.frac (1) (1123072911137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16146520650216936163254089634721482066138255584637266567907456866673715543489180391365954038577703427403159379948631944614319468638794340255719681933394720063488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (26910867750361560272090149391202470110230425974395444279845761444456192572481967318943256730962839045671932299914386574357199114397990567092866136555657866772480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((693103513999129457266052809907093423916211860920339895830604216489956100771001865232355648702827448250223187864082071483695696716043128 : Int) * 16146520650216936163254089634721482066138255584637266567907456866673715543489180391365954038577703427403159379948631944614319468638794340255719681933394720063488 - (689582530593406615268804559436258417399710765521947221872939194668166768523939493516259717336684145292663086252683585399470550181688481 : Int) * 32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685) * (26910867750361560272090149391202470110230425974395444279845761444456192572481967318943256730962839045671932299914386574357199114397990567092866136555657866772480 : Int) = (570577471694922015654312187227810130378627949165590741748195690698868651709166524822507673552519537854782607019171366667431024568200066085011304588650425788489 : Int) * 32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685 * 16146520650216936163254089634721482066138255584637266567907456866673715543489180391365954038577703427403159379948631944614319468638794340255719681933394720063488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogP6) / ((1 : Rat) - (q11EdgeS002G036082P01LogY ^ 2))))) = N3.frac (570577471694922015654312187227810130378627949165590741748195690698868651709166524822507673552519537854782607019171366667431024568200066085011304588650425788489) (26910867750361560272090149391202470110230425974395444279845761444456192572481967318943256730962839045671932299914386574357199114397990567092866136555657866772480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G036082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (26910867750361560272090149391202470110230425974395444279845761444456192572481967318943256730962839045671932299914386574357199114397990567092866136555657866772480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2566420340572505976876273097152945529006044957580131938919616836972827203033634883779836342903407959525292615882338197169990455093192154607092488914075648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((570577471694922015654312187227810130378627949165590741748195690698868651709166524822507673552519537854782607019171366667431024568200066085011304588650425788489 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 26910867750361560272090149391202470110230425974395444279845761444456192572481967318943256730962839045671932299914386574357199114397990567092866136555657866772480) * (2566420340572505976876273097152945529006044957580131938919616836972827203033634883779836342903407959525292615882338197169990455093192154607092488914075648000000000000000000000 : Int) = (3612228554426600391384629522339444626103295172214778852023484991516187376033667777955834428771540480406463092060794087434216694663192201286809505603644676837811266414319320057 : Int) * 26910867750361560272090149391202470110230425974395444279845761444456192572481967318943256730962839045671932299914386574357199114397990567092866136555657866772480 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogP6) / ((1 : Rat) - (q11EdgeS002G036082P01LogY ^ 2))))) + ((q11EdgeS002G036082P01LogK : Rat) * L2.lo)) = N3.frac (3612228554426600391384629522339444626103295172214778852023484991516187376033667777955834428771540480406463092060794087434216694663192201286809505603644676837811266414319320057) (2566420340572505976876273097152945529006044957580131938919616836972827203033634883779836342903407959525292615882338197169990455093192154607092488914075648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16146520650216936163254089634721482066138255584637266567907456866673715543489180391365954038577703427403159379948631944614319468638794340255719681933394720063488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (80732603251084680816270448173607410330691277923186332839537284333368577717445901956829770192888517137015796899743159723071597343193971701278598409666973600317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((693103513999129457266052809907093423916211860920339895830604216489956100771001865232355648702827448250223187864082071483695696716043128 : Int) * 16146520650216936163254089634721482066138255584637266567907456866673715543489180391365954038577703427403159379948631944614319468638794340255719681933394720063488 + (689582530593406615268804559436258417399710765521947221872939194668166768523939493516259717336684145292663086252683585399470550181688481 : Int) * 32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685) * (80732603251084680816270448173607410330691277923186332839537284333368577717445901956829770192888517137015796899743159723071597343193971701278598409666973600317440 : Int) = (1711732415084766046962943457508736325202036535542366587828761069204261174599718303859469702325243852959282983654687466843746000335462725090887908471453094250277 : Int) * 32689718623371023315077316062850215079728473321924871666443401620093779004825218455084152081682686474676888550291204020185435835031155685 * 16146520650216936163254089634721482066138255584637266567907456866673715543489180391365954038577703427403159379948631944614319468638794340255719681933394720063488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogP6) / ((1 : Rat) - (q11EdgeS002G036082P01LogY ^ 2))))) = N3.frac (1711732415084766046962943457508736325202036535542366587828761069204261174599718303859469702325243852959282983654687466843746000335462725090887908471453094250277) (80732603251084680816270448173607410330691277923186332839537284333368577717445901956829770192888517137015796899743159723071597343193971701278598409666973600317440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (80732603251084680816270448173607410330691277923186332839537284333368577717445901956829770192888517137015796899743159723071597343193971701278598409666973600317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1123072911137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (80732603251084680816270448173607410330691277923186332839537284333368577717445901956829770192888517137015796899743159723071597343193971701278598409666973600317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1711732415084766046962943457508736325202036535542366587828761069204261174599718303859469702325243852959282983654687466843746000335462725090887908471453094250277 : Int) * 1123072911137 + (1 : Int) * 80732603251084680816270448173607410330691277923186332839537284333368577717445901956829770192888517137015796899743159723071597343193971701278598409666973600317440) * (80732603251084680816270448173607410330691277923186332839537284333368577717445901956829770192888517137015796899743159723071597343193971701278598409666973600317440 : Int) = (1711732415156651498433187648951839340217151878551134498473331080635363347063485956866202880929092596956066322692464756310901237477560732523574124053230746863397 : Int) * 80732603251084680816270448173607410330691277923186332839537284333368577717445901956829770192888517137015796899743159723071597343193971701278598409666973600317440 * 1123072911137 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogP6) / ((1 : Rat) - (q11EdgeS002G036082P01LogY ^ 2))))) + ((q11EdgeS002G036082P01LogUp - q11EdgeS002G036082P01LogDown) / q11EdgeS002G036082P01LogDown)) = N3.frac (1711732415156651498433187648951839340217151878551134498473331080635363347063485956866202880929092596956066322692464756310901237477560732523574124053230746863397) (80732603251084680816270448173607410330691277923186332839537284333368577717445901956829770192888517137015796899743159723071597343193971701278598409666973600317440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G036082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (80732603251084680816270448173607410330691277923186332839537284333368577717445901956829770192888517137015796899743159723071597343193971701278598409666973600317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7699261021717517930628819291458836587018134872740395816758850510918481609100904651339509028710223878575877847647014591509971365279576463821277466742226944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1711732415156651498433187648951839340217151878551134498473331080635363347063485956866202880929092596956066322692464756310901237477560732523574124053230746863397 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 80732603251084680816270448173607410330691277923186332839537284333368577717445901956829770192888517137015796899743159723071597343193971701278598409666973600317440) * (7699261021717517930628819291458836587018134872740395816758850510918481609100904651339509028710223878575877847647014591509971365279576463821277466742226944000000000000000000000 : Int) = (10836685663286656705048331725527643485883757980576524312979837467032190406605857626838677241822512694433784612526216919073608007647227251378079445782574370641425208241383820309 : Int) * 80732603251084680816270448173607410330691277923186332839537284333368577717445901956829770192888517137015796899743159723071597343193971701278598409666973600317440 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogP6) / ((1 : Rat) - (q11EdgeS002G036082P01LogY ^ 2))))) + ((q11EdgeS002G036082P01LogUp - q11EdgeS002G036082P01LogDown) / q11EdgeS002G036082P01LogDown)) + ((q11EdgeS002G036082P01LogK : Rat) * L2.hi)) = N3.frac (10836685663286656705048331725527643485883757980576524312979837467032190406605857626838677241822512694433784612526216919073608007647227251378079445782574370641425208241383820309) (7699261021717517930628819291458836587018134872740395816758850510918481609100904651339509028710223878575877847647014591509971365279576463821277466742226944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2566420340572505976876273097152945529006044957580131938919616836972827203033634883779836342903407959525292615882338197169990455093192154607092488914075648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1547559156615 : Int) * 2566420340572505976876273097152945529006044957580131938919616836972827203033634883779836342903407959525292615882338197169990455093192154607092488914075648000000000000000000000 ≤ (3612228554426600391384629522339444626103295172214778852023484991516187376033667777955834428771540480406463092060794087434216694663192201286809505603644676837811266414319320057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570390813500806179721775927019820929791307997335687897646316077338898899653368448615639382547372066671394939362056797020347297321822502725005087069738360280234430917595103232 rfl
  have hInt114 : (3612228554426600391384629522339444626103295172214778852023484991516187376033667777955834428771540480406463092060794087434216694663192201286809505603644676837811266414319320057 : Int) * 1099511627776 < ((1547559156615 : Int)+1) * 2566420340572505976876273097152945529006044957580131938919616836972827203033634883779836342903407959525292615882338197169990455093192154607092488914075648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996029527071699797154497170133124599214736960244444041273300759633928303380266435164196960356035892853897676520281400149643157771369651882087401844337287719765569082404896767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogP6) / ((1 : Rat) - (q11EdgeS002G036082P01LogY ^ 2))))) + ((q11EdgeS002G036082P01LogK : Rat) * L2.lo))) = N3.frac (1547559156615) 1099511627776 := root129_rdn_cert (1547559156615 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7699261021717517930628819291458836587018134872740395816758850510918481609100904651339509028710223878575877847647014591509971365279576463821277466742226944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1547559156617 : Int)-1) * 7699261021717517930628819291458836587018134872740395816758850510918481609100904651339509028710223878575877847647014591509971365279576463821277466742226944000000000000000000000 < (10836685663286656705048331725527643485883757980576524312979837467032190406605857626838677241822512694433784612526216919073608007647227251378079445782574370641425208241383820309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1549647351802755054214300763104917188259399399560003113850311250475230272296271960645521753884300900430962858477362443179673734758677649720565909421114426043694594738077302783 rfl
  have hInt118 : (10836685663286656705048331725527643485883757980576524312979837467032190406605857626838677241822512694433784612526216919073608007647227251378079445782574370641425208241383820309 : Int) * 1099511627776 ≤ (1547559156617 : Int) * 7699261021717517930628819291458836587018134872740395816758850510918481609100904651339509028710223878575877847647014591509971365279576463821277466742226944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6149613669914762876414518528353919398758735473180392702908539260443251336804632690693987274825922978144914989169652148330297630520898814100711557321112517956305405261922697216 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogP6) / ((1 : Rat) - (q11EdgeS002G036082P01LogY ^ 2))))) + ((q11EdgeS002G036082P01LogUp - q11EdgeS002G036082P01LogDown) / q11EdgeS002G036082P01LogDown)) + ((q11EdgeS002G036082P01LogK : Rat) * L2.hi))) = N3.frac (1547559156617) 1099511627776 := root129_rup_cert (1547559156617 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G036082P01LogPositive.lo = N3.frac (1547559156615) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G036082P01LogPositive.hi = N3.frac (1547559156617) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1547559156615 : Int) * 1099511627776 = (1547559156615 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogP6) / ((1 : Rat) - (q11EdgeS002G036082P01LogY ^ 2))))) + ((q11EdgeS002G036082P01LogK : Rat) * L2.lo))) = q11EdgeS002G036082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1547559156617 : Int) * 1099511627776 = (1547559156617 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P01LogY * q11EdgeS002G036082P01LogP6) / ((1 : Rat) - (q11EdgeS002G036082P01LogY ^ 2))))) + ((q11EdgeS002G036082P01LogUp - q11EdgeS002G036082P01LogDown) / q11EdgeS002G036082P01LogDown)) + ((q11EdgeS002G036082P01LogK : Rat) * L2.hi))) = q11EdgeS002G036082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G036082P01LogValue : QI := ⟨((1547559156615 : Rat) / 1099511627776), ((1547559156617 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082P01LogValue_exact : logI q11EdgeS002G036082P01LogArgument = q11EdgeS002G036082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082P01LogArgument q11EdgeS002G036082P01LogK q11EdgeS002G036082P01LogPositive q11EdgeS002G036082P01LogValue q11EdgeS002G036082P01LogK_exact q11EdgeS002G036082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P01LogArgument = N3.frac (25947312060425487555565098313813381482483169) (6350738905069503577598960283702105006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6350738905069503577598960283702105006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6350738905069503577598960283702105006249999 rfl
  have hInt7 : (0 : Int) * 6350738905069503577598960283702105006250000 < (25947312060425487555565098313813381482483169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25947312060425487555565098313813381482483168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P01LogPositive.lo = N3.frac (1547559156615) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G036082P01LogPositive.hi = N3.frac (1547559156617) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G036082P01LogValue.lo = N3.frac (1547559156615) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G036082P01LogValue.hi = N3.frac (1547559156617) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1547559156615 : Int) * 1099511627776 = (1547559156615 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G036082P01LogPositive.lo = q11EdgeS002G036082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1547559156617 : Int) * 1099511627776 = (1547559156617 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G036082P01LogPositive.hi = q11EdgeS002G036082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082P01AtanMagnitude : Rat := ((723994383487307075641 : Rat) / 73274234925000000000)
def q11EdgeS002G036082P01AtanReduced : Rat := ((73274234925000000000 : Rat) / 723994383487307075641)
def q11EdgeS002G036082P01AtanRatio : Rat := ((73274234925000000000 : Rat) / 723994383487307075641)
def q11EdgeS002G036082P01AtanDown : Rat := ((27819923453 : Rat) / 274877906944)
def q11EdgeS002G036082P01AtanUp : Rat := ((111279693813 : Rat) / 1099511627776)
def q11EdgeS002G036082P01AtanIndex : Nat := 0
theorem q11EdgeS002G036082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082P01AtanArgument = q11EdgeS002G036082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082P01AtanArgument = N3.frac (723994383487307075641) (73274234925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73274234925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73274234924999999999 rfl
  have hInt5 : (0 : Int) * 73274234925000000000 ≤ (723994383487307075641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 723994383487307075641 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082P01AtanMagnitude = N3.frac (723994383487307075641) (73274234925000000000) := rfl
  have hInt8 : (73274234925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73274234925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (723994383487307075641 : Int) * 73274234925000000000 = (723994383487307075641 : Int) * 73274234925000000000 := rfl
  have hBridge11 : q11EdgeS002G036082P01AtanArgument = q11EdgeS002G036082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082P01AtanMagnitude = q11EdgeS002G036082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G036082P01AtanMagnitude = N3.frac (723994383487307075641) (73274234925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73274234925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73274234924999999999 rfl
  have hInt5 : (1 : Int) * 73274234925000000000 < (723994383487307075641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650720148562307075640 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73274234925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (723994383487307075641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (723994383487307075641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73274234925000000000 * (723994383487307075641 : Int) = (73274234925000000000 : Int) * 1 * (723994383487307075641 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082P01AtanMagnitude) = N3.frac (73274234925000000000) (723994383487307075641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082P01AtanReduced = N3.frac (73274234925000000000) (723994383487307075641) := rfl
  have hInt14 : (723994383487307075641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (723994383487307075641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73274234925000000000 : Int) * 723994383487307075641 = (73274234925000000000 : Int) * 723994383487307075641 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082P01AtanMagnitude) = q11EdgeS002G036082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082P01AtanIndex_exact : atIdx q11EdgeS002G036082P01AtanReduced = q11EdgeS002G036082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G036082P01AtanReduced = N3.frac (73274234925000000000) (723994383487307075641) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (723994383487307075641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 723994383487307075640 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (73274234925000000000 : Int) * 8 < (1 : Int) * 723994383487307075641 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137800504087307075640 rfl
  have hBridge13 : q11EdgeS002G036082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G036082P01AtanIndex]
theorem q11EdgeS002G036082P01AtanRatio_exact : (q11EdgeS002G036082P01AtanReduced - (q11EdgeS002G036082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082P01AtanReduced * ((q11EdgeS002G036082P01AtanIndex : Rat) / 4)) = q11EdgeS002G036082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G036082P01AtanReduced = N3.frac (73274234925000000000) (723994383487307075641) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G036082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G036082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G036082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (723994383487307075641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (723994383487307075641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73274234925000000000 : Int) * 1 - (0 : Int) * 723994383487307075641) * (723994383487307075641 : Int) = (73274234925000000000 : Int) * 723994383487307075641 * 1 := rfl
  have hBridge16 : (q11EdgeS002G036082P01AtanReduced - ((q11EdgeS002G036082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (73274234925000000000) (723994383487307075641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (723994383487307075641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73274234925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 723994383487307075641 * 1 := rfl
  have hBridge22 : (q11EdgeS002G036082P01AtanReduced * ((q11EdgeS002G036082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082P01AtanReduced * ((q11EdgeS002G036082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (723994383487307075641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (723994383487307075641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73274234925000000000 : Int) * 1 * (723994383487307075641 : Int) = (73274234925000000000 : Int) * 723994383487307075641 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P01AtanReduced - ((q11EdgeS002G036082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P01AtanReduced * ((q11EdgeS002G036082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73274234925000000000) (723994383487307075641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082P01AtanRatio = N3.frac (73274234925000000000) (723994383487307075641) := rfl
  have hInt35 : (723994383487307075641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (723994383487307075641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73274234925000000000 : Int) * 723994383487307075641 = (73274234925000000000 : Int) * 723994383487307075641 := rfl
  have hBridge38 : ((q11EdgeS002G036082P01AtanReduced - ((q11EdgeS002G036082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P01AtanReduced * ((q11EdgeS002G036082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082P01AtanDown_exact : rdn q11EdgeS002G036082P01AtanRatio = q11EdgeS002G036082P01AtanDown := by
  have hBridge1 : q11EdgeS002G036082P01AtanRatio = N3.frac (73274234925000000000) (723994383487307075641) := rfl
  have hInt2 : 0 < (723994383487307075641 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111279693812 : Int) * 723994383487307075641 ≤ (73274234925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352539111048396366508 rfl
  have hInt4 : (73274234925000000000 : Int) * 1099511627776 < ((111279693812 : Int)+1) * 723994383487307075641 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371455272438910709132 rfl
  have hBridge5 : (rdn q11EdgeS002G036082P01AtanRatio) = N3.frac (111279693812) 1099511627776 := root129_rdn_cert (111279693812 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111279693812 : Int) * 274877906944 = (27819923453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082P01AtanRatio) = q11EdgeS002G036082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082P01AtanUp_exact : rup q11EdgeS002G036082P01AtanRatio = q11EdgeS002G036082P01AtanUp := by
  have hBridge1 : q11EdgeS002G036082P01AtanRatio = N3.frac (73274234925000000000) (723994383487307075641) := rfl
  have hInt2 : 0 < (723994383487307075641 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111279693813 : Int)-1) * 723994383487307075641 < (73274234925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352539111048396366507 rfl
  have hInt4 : (73274234925000000000 : Int) * 1099511627776 ≤ (111279693813 : Int) * 723994383487307075641 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371455272438910709133 rfl
  have hBridge5 : (rup q11EdgeS002G036082P01AtanRatio) = N3.frac (111279693813) 1099511627776 := root129_rup_cert (111279693813 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P01AtanUp = N3.frac (111279693813) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111279693813 : Int) * 1099511627776 = (111279693813 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082P01AtanRatio) = q11EdgeS002G036082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082P01AtanH0 : Rat := ((1214862841924210434805579968019093135873406700574070293001493092163314317484446871513456199706012014432717787286570059 : Rat) / (495 * 2 ^ 380))
def q11EdgeS002G036082P01AtanH1 : Rat := ((5344963774664260344560760743837219951752143032648334489512810956154987839114991974492043166029 : Rat) / (495 * 2 ^ 304))
def q11EdgeS002G036082P01AtanH2 : Rat := ((42394575454788125533897199011335259068027773688775261762130124047445979 : Rat) / (495 * 2 ^ 228))
def q11EdgeS002G036082P01AtanH3 : Rat := ((560725027193645988467445433924015878387489125359 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G036082P01AtanH4 : Rat := ((824170967716680542621615 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G036082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P01AtanP1 : Rat := ((773948140930779443209 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G036082P01AtanP2 : Rat := ((598995724850209638510032734420456056217681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G036082P01AtanP3 : Rat := ((463591627673304435595561698403119375565645502369485123681178329 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G036082P01AtanP4 : Rat := ((358795878388828052665047107451122128868254621275979884354862374349833725499657017761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G036082P01AtanP5 : Rat := ((277689403052659496052372702689788387799537419473201839880758556469740532128892077936373818852053003835049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G036082P01AtanP6 : Rat := ((214917197248783726981465186475828717444002410907771551825318389189527471267233941131221099168912414339147962815002849899232241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G036082P01AtanH6_exact : hsum (-q11EdgeS002G036082P01AtanDown ^ 2) 6 0 = q11EdgeS002G036082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge8 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (-773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082P01AtanH5_exact : hsum (-q11EdgeS002G036082P01AtanDown ^ 2) 5 1 = q11EdgeS002G036082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge8 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (-773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-773948140930779443209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH6)) = q11EdgeS002G036082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P01AtanDown ^ 2) 5 0 q11EdgeS002G036082P01AtanH6 q11EdgeS002G036082P01AtanH5 q11EdgeS002G036082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_89f35fddca6f6545 : q11EdgeS002G036082P01AtanH4 = N3.frac (824170967716680542621615) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanH4_exact : hsum (-q11EdgeS002G036082P01AtanDown ^ 2) 4 2 = q11EdgeS002G036082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge8 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (-773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P01AtanH4 = N3.frac (824170967716680542621615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_89f35fddca6f6545
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-773948140930779443209 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-773948140930779443209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH5) = N3.frac (-773948140930779443209) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-773948140930779443209 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824170967716680542621615 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH5)) = N3.frac (824170967716680542621615) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824170967716680542621615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824170967716680542621615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH5)) = q11EdgeS002G036082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P01AtanDown ^ 2) 4 1 q11EdgeS002G036082P01AtanH5 q11EdgeS002G036082P01AtanH4 q11EdgeS002G036082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2dc6b538193f4579 : q11EdgeS002G036082P01AtanH3 = N3.frac (560725027193645988467445433924015878387489125359) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanH3_exact : hsum (-q11EdgeS002G036082P01AtanDown ^ 2) 3 3 = q11EdgeS002G036082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge8 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (-773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P01AtanH3 = N3.frac (560725027193645988467445433924015878387489125359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2dc6b538193f4579
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P01AtanH4 = N3.frac (824170967716680542621615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_89f35fddca6f6545
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-773948140930779443209 : Int) * (824170967716680542621615 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-637865588273446347376544282569170802868362535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH4) = N3.frac (-637865588273446347376544282569170802868362535) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-637865588273446347376544282569170802868362535 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560725027193645988467445433924015878387489125359 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH4)) = N3.frac (560725027193645988467445433924015878387489125359) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560725027193645988467445433924015878387489125359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560725027193645988467445433924015878387489125359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH4)) = q11EdgeS002G036082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P01AtanDown ^ 2) 3 2 q11EdgeS002G036082P01AtanH4 q11EdgeS002G036082P01AtanH3 q11EdgeS002G036082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8f5e67196ff56a1f : q11EdgeS002G036082P01AtanH2 = N3.frac (42394575454788125533897199011335259068027773688775261762130124047445979) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanH2_exact : hsum (-q11EdgeS002G036082P01AtanDown ^ 2) 2 4 = q11EdgeS002G036082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge8 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (-773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P01AtanH2 = N3.frac (42394575454788125533897199011335259068027773688775261762130124047445979) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8f5e67196ff56a1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P01AtanH3 = N3.frac (560725027193645988467445433924015878387489125359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2dc6b538193f4579
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-773948140930779443209 : Int) * (560725027193645988467445433924015878387489125359 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-61996013195697580171070577300767183802692615305801009587598917462433 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH3) = N3.frac (-61996013195697580171070577300767183802692615305801009587598917462433) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-61996013195697580171070577300767183802692615305801009587598917462433 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42394575454788125533897199011335259068027773688775261762130124047445979 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH3)) = N3.frac (42394575454788125533897199011335259068027773688775261762130124047445979) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42394575454788125533897199011335259068027773688775261762130124047445979 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42394575454788125533897199011335259068027773688775261762130124047445979 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH3)) = q11EdgeS002G036082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P01AtanDown ^ 2) 2 3 q11EdgeS002G036082P01AtanH3 q11EdgeS002G036082P01AtanH2 q11EdgeS002G036082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8eff3da2615c0a15 : q11EdgeS002G036082P01AtanH1 = N3.frac (5344963774664260344560760743837219951752143032648334489512810956154987839114991974492043166029) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanH1_exact : hsum (-q11EdgeS002G036082P01AtanDown ^ 2) 1 5 = q11EdgeS002G036082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge8 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (-773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P01AtanH1 = N3.frac (5344963774664260344560760743837219951752143032648334489512810956154987839114991974492043166029) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8eff3da2615c0a15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P01AtanH2 = N3.frac (42394575454788125533897199011335259068027773688775261762130124047445979) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8f5e67196ff56a1f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-773948140930779443209 : Int) * (42394575454788125533897199011335259068027773688775261762130124047445979 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-32811202858782923187935873563538393423733526629737212166599830140578792260216929832125906611 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH2) = N3.frac (-32811202858782923187935873563538393423733526629737212166599830140578792260216929832125906611) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-32811202858782923187935873563538393423733526629737212166599830140578792260216929832125906611 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5344963774664260344560760743837219951752143032648334489512810956154987839114991974492043166029 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH2)) = N3.frac (5344963774664260344560760743837219951752143032648334489512810956154987839114991974492043166029) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5344963774664260344560760743837219951752143032648334489512810956154987839114991974492043166029 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5344963774664260344560760743837219951752143032648334489512810956154987839114991974492043166029 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH2)) = q11EdgeS002G036082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P01AtanDown ^ 2) 1 4 q11EdgeS002G036082P01AtanH2 q11EdgeS002G036082P01AtanH1 q11EdgeS002G036082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fe166fb2f5ad4b54 : q11EdgeS002G036082P01AtanH0 = N3.frac (1214862841924210434805579968019093135873406700574070293001493092163314317484446871513456199706012014432717787286570059) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanH0_exact : hsum (-q11EdgeS002G036082P01AtanDown ^ 2) 0 6 = q11EdgeS002G036082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge8 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (-773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P01AtanH0 = N3.frac (1214862841924210434805579968019093135873406700574070293001493092163314317484446871513456199706012014432717787286570059) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fe166fb2f5ad4b54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P01AtanH1 = N3.frac (5344963774664260344560760743837219951752143032648334489512810956154987839114991974492043166029) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8eff3da2615c0a15
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-773948140930779443209 : Int) * (5344963774664260344560760743837219951752143032648334489512810956154987839114991974492043166029 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-4136724776743765824302835079099916221247733105954463288157235030537699821248081777172662554490063204737266163547061 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH1) = N3.frac (-4136724776743765824302835079099916221247733105954463288157235030537699821248081777172662554490063204737266163547061) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-4136724776743765824302835079099916221247733105954463288157235030537699821248081777172662554490063204737266163547061 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1214862841924210434805579968019093135873406700574070293001493092163314317484446871513456199706012014432717787286570059 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH1)) = N3.frac (1214862841924210434805579968019093135873406700574070293001493092163314317484446871513456199706012014432717787286570059) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1214862841924210434805579968019093135873406700574070293001493092163314317484446871513456199706012014432717787286570059 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1214862841924210434805579968019093135873406700574070293001493092163314317484446871513456199706012014432717787286570059 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P01AtanDown ^ 2)) * q11EdgeS002G036082P01AtanH1)) = q11EdgeS002G036082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P01AtanDown ^ 2) 0 5 q11EdgeS002G036082P01AtanH1 q11EdgeS002G036082P01AtanH0 q11EdgeS002G036082P01AtanH1_exact hBridge33
theorem q11EdgeS002G036082P01AtanP0_exact : (q11EdgeS002G036082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G036082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8090b2edf467313e : q11EdgeS002G036082P01AtanP1 = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanP1_exact : (q11EdgeS002G036082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G036082P01AtanP1 = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8090b2edf467313e
  have hBridge2 : q11EdgeS002G036082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge10 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (773948140930779443209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P01AtanP0 * (q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (773948140930779443209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (773948140930779443209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P01AtanP0 * (q11EdgeS002G036082P01AtanDown ^ 2)) = q11EdgeS002G036082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P01AtanDown ^ 2) 0 q11EdgeS002G036082P01AtanP0 q11EdgeS002G036082P01AtanP1 q11EdgeS002G036082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_47b11783a3211db2 : q11EdgeS002G036082P01AtanP2 = N3.frac (598995724850209638510032734420456056217681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanP2_exact : (q11EdgeS002G036082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G036082P01AtanP2 = N3.frac (598995724850209638510032734420456056217681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_47b11783a3211db2
  have hBridge2 : q11EdgeS002G036082P01AtanP1 = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8090b2edf467313e
  have hBridge3 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge10 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (773948140930779443209 : Int) * (773948140930779443209 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (598995724850209638510032734420456056217681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P01AtanP1 * (q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (598995724850209638510032734420456056217681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (598995724850209638510032734420456056217681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (598995724850209638510032734420456056217681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P01AtanP1 * (q11EdgeS002G036082P01AtanDown ^ 2)) = q11EdgeS002G036082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P01AtanDown ^ 2) 1 q11EdgeS002G036082P01AtanP1 q11EdgeS002G036082P01AtanP2 q11EdgeS002G036082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5dc093e483ccf242 : q11EdgeS002G036082P01AtanP3 = N3.frac (463591627673304435595561698403119375565645502369485123681178329) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanP3_exact : (q11EdgeS002G036082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G036082P01AtanP3 = N3.frac (463591627673304435595561698403119375565645502369485123681178329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5dc093e483ccf242
  have hBridge2 : q11EdgeS002G036082P01AtanP2 = N3.frac (598995724850209638510032734420456056217681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_47b11783a3211db2
  have hBridge3 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge10 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (598995724850209638510032734420456056217681 : Int) * (773948140930779443209 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (463591627673304435595561698403119375565645502369485123681178329 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P01AtanP2 * (q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (463591627673304435595561698403119375565645502369485123681178329) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (463591627673304435595561698403119375565645502369485123681178329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (463591627673304435595561698403119375565645502369485123681178329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P01AtanP2 * (q11EdgeS002G036082P01AtanDown ^ 2)) = q11EdgeS002G036082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P01AtanDown ^ 2) 2 q11EdgeS002G036082P01AtanP2 q11EdgeS002G036082P01AtanP3 q11EdgeS002G036082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5904dd923deb3d95 : q11EdgeS002G036082P01AtanP4 = N3.frac (358795878388828052665047107451122128868254621275979884354862374349833725499657017761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanP4_exact : (q11EdgeS002G036082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G036082P01AtanP4 = N3.frac (358795878388828052665047107451122128868254621275979884354862374349833725499657017761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5904dd923deb3d95
  have hBridge2 : q11EdgeS002G036082P01AtanP3 = N3.frac (463591627673304435595561698403119375565645502369485123681178329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5dc093e483ccf242
  have hBridge3 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge10 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (463591627673304435595561698403119375565645502369485123681178329 : Int) * (773948140930779443209 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (358795878388828052665047107451122128868254621275979884354862374349833725499657017761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P01AtanP3 * (q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (358795878388828052665047107451122128868254621275979884354862374349833725499657017761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358795878388828052665047107451122128868254621275979884354862374349833725499657017761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (358795878388828052665047107451122128868254621275979884354862374349833725499657017761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P01AtanP3 * (q11EdgeS002G036082P01AtanDown ^ 2)) = q11EdgeS002G036082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P01AtanDown ^ 2) 3 q11EdgeS002G036082P01AtanP3 q11EdgeS002G036082P01AtanP4 q11EdgeS002G036082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bc339ced171b0357 : q11EdgeS002G036082P01AtanP5 = N3.frac (277689403052659496052372702689788387799537419473201839880758556469740532128892077936373818852053003835049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanP5_exact : (q11EdgeS002G036082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G036082P01AtanP5 = N3.frac (277689403052659496052372702689788387799537419473201839880758556469740532128892077936373818852053003835049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bc339ced171b0357
  have hBridge2 : q11EdgeS002G036082P01AtanP4 = N3.frac (358795878388828052665047107451122128868254621275979884354862374349833725499657017761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5904dd923deb3d95
  have hBridge3 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge10 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358795878388828052665047107451122128868254621275979884354862374349833725499657017761 : Int) * (773948140930779443209 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (277689403052659496052372702689788387799537419473201839880758556469740532128892077936373818852053003835049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P01AtanP4 * (q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (277689403052659496052372702689788387799537419473201839880758556469740532128892077936373818852053003835049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (277689403052659496052372702689788387799537419473201839880758556469740532128892077936373818852053003835049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (277689403052659496052372702689788387799537419473201839880758556469740532128892077936373818852053003835049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P01AtanP4 * (q11EdgeS002G036082P01AtanDown ^ 2)) = q11EdgeS002G036082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P01AtanDown ^ 2) 4 q11EdgeS002G036082P01AtanP4 q11EdgeS002G036082P01AtanP5 q11EdgeS002G036082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_affd39c9f22bbcc4 : q11EdgeS002G036082P01AtanP6 = N3.frac (214917197248783726981465186475828717444002410907771551825318389189527471267233941131221099168912414339147962815002849899232241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanP6_exact : (q11EdgeS002G036082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G036082P01AtanP6 = N3.frac (214917197248783726981465186475828717444002410907771551825318389189527471267233941131221099168912414339147962815002849899232241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_affd39c9f22bbcc4
  have hBridge2 : q11EdgeS002G036082P01AtanP5 = N3.frac (277689403052659496052372702689788387799537419473201839880758556469740532128892077936373818852053003835049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bc339ced171b0357
  have hBridge3 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27819923453 : Int) * (27819923453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (773948140930779443209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P01AtanDown ^ 2) = (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanDown) := pow_two q11EdgeS002G036082P01AtanDown
  have hBridge10 : (q11EdgeS002G036082P01AtanDown ^ 2) = N3.frac (773948140930779443209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (277689403052659496052372702689788387799537419473201839880758556469740532128892077936373818852053003835049 : Int) * (773948140930779443209 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (214917197248783726981465186475828717444002410907771551825318389189527471267233941131221099168912414339147962815002849899232241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P01AtanP5 * (q11EdgeS002G036082P01AtanDown ^ 2)) = N3.frac (214917197248783726981465186475828717444002410907771551825318389189527471267233941131221099168912414339147962815002849899232241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214917197248783726981465186475828717444002410907771551825318389189527471267233941131221099168912414339147962815002849899232241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (214917197248783726981465186475828717444002410907771551825318389189527471267233941131221099168912414339147962815002849899232241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P01AtanP5 * (q11EdgeS002G036082P01AtanDown ^ 2)) = q11EdgeS002G036082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P01AtanDown ^ 2) 5 q11EdgeS002G036082P01AtanP5 q11EdgeS002G036082P01AtanP6 q11EdgeS002G036082P01AtanP5_exact hBridge19
def q11EdgeS002G036082P01AtanSeries : QI := ⟨((33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701 : Rat) / (6435 * 2 ^ 494)), ((33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS002G036082P01AtanShifted : QI := ⟨((33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701 : Rat) / (6435 * 2 ^ 494)), ((33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS002G036082P01AtanPositive : QI := ⟨((9227702515908271339904356835898661004607323254174491507375835504794246912670013756164824664141080343364912208806716719698744068777110352706869636350090866149955528009 : Rat) / (122737884521484375 * 2 ^ 494)), ((9227702515914093720962782381477093604878322675445162535518424618293105474946289455801086083797688176658232388999540795595983070767393746141766331836676871397039086263 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS002G036082P01AtanValue : QI := ⟨((404051691137 : Rat) / 274877906944), ((808103382275 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_60b6aa9cbed47299 : q11EdgeS002G036082P01AtanSeries.lo = N3.frac (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4384bf277355f880 : q11EdgeS002G036082P01AtanSeries.hi = N3.frac (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanSeries_exact : atser q11EdgeS002G036082P01AtanRatio = q11EdgeS002G036082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082P01AtanRatio q11EdgeS002G036082P01AtanDown q11EdgeS002G036082P01AtanUp q11EdgeS002G036082P01AtanH0 q11EdgeS002G036082P01AtanP6 q11EdgeS002G036082P01AtanSeries
    q11EdgeS002G036082P01AtanDown_exact q11EdgeS002G036082P01AtanUp_exact q11EdgeS002G036082P01AtanH0_exact q11EdgeS002G036082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P01AtanDown = N3.frac (27819923453) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G036082P01AtanUp = N3.frac (111279693813) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082P01AtanH0 = N3.frac (1214862841924210434805579968019093135873406700574070293001493092163314317484446871513456199706012014432717787286570059) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fe166fb2f5ad4b54
  have hBridge7 : q11EdgeS002G036082P01AtanP6 = N3.frac (214917197248783726981465186475828717444002410907771551825318389189527471267233941131221099168912414339147962815002849899232241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_affd39c9f22bbcc4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (27819923453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27819923453 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G036082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (27819923453 : Int) * (1214862841924210434805579968019093135873406700574070293001493092163314317484446871513456199706012014432717787286570059 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (33797391268225573523755081647561359082475902708307926707942819438691678487196251483549677735289535345416540061063915616301693727 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanH0) = N3.frac (33797391268225573523755081647561359082475902708307926707942819438691678487196251483549677735289535345416540061063915616301693727) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27819923453 : Int) * (214917197248783726981465186475828717444002410907771551825318389189527471267233941131221099168912414339147962815002849899232241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5978979976194465481976412237541925754031312885401656814591380014605916959895105149314079207297665284176515906754269684173489708089648173 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanP6) = N3.frac (5978979976194465481976412237541925754031312885401656814591380014605916959895105149314079207297665284176515906754269684173489708089648173) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5978979976194465481976412237541925754031312885401656814591380014605916959895105149314079207297665284176515906754269684173489708089648173 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5978979976194465481976412237541925754031312885401656814591380014605916959895105149314079207297665284176515906754269684173489708089648173 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanP6) / (13 : Rat)) = N3.frac (5978979976194465481976412237541925754031312885401656814591380014605916959895105149314079207297665284176515906754269684173489708089648173) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((33797391268225573523755081647561359082475902708307926707942819438691678487196251483549677735289535345416540061063915616301693727 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5978979976194465481976412237541925754031312885401656814591380014605916959895105149314079207297665284176515906754269684173489708089648173 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanH0) - ((q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanP6) / (13 : Rat))) = N3.frac (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((33797391268225573523755081647561359082475902708307926707942819438691678487196251483549677735289535345416540061063915616301693727 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5978979976194465481976412237541925754031312885401656814591380014605916959895105149314079207297665284176515906754269684173489708089648173 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (33197562888570888786819460452227949675349242952231576667246328779525120018712918756382544466238525324291342123240229723874207292118938407861625174323971 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanH0) + ((q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanP6) / (13 : Rat))) = N3.frac (33197562888570888786819460452227949675349242952231576667246328779525120018712918756382544466238525324291342123240229723874207292118938407861625174323971) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((111279693813 : Int) * 274877906944 - (27819923453 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G036082P01AtanUp - q11EdgeS002G036082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((33197562888570888786819460452227949675349242952231576667246328779525120018712918756382544466238525324291342123240229723874207292118938407861625174323971 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanH0) + ((q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P01AtanUp - q11EdgeS002G036082P01AtanDown)) = N3.frac (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G036082P01AtanSeries.lo = N3.frac (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_60b6aa9cbed47299
  have hBridge52 : q11EdgeS002G036082P01AtanSeries.hi = N3.frac (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4384bf277355f880
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanH0) - ((q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanP6) / (13 : Rat))) = q11EdgeS002G036082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanH0) + ((q11EdgeS002G036082P01AtanDown * q11EdgeS002G036082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P01AtanUp - q11EdgeS002G036082P01AtanDown)) = q11EdgeS002G036082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_97e58309f95e3cd9 : q11EdgeS002G036082P01AtanShifted.lo = N3.frac (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7be4fbc3b678933e : q11EdgeS002G036082P01AtanShifted.hi = N3.frac (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanShifted_exact : atanS q11EdgeS002G036082P01AtanReduced = q11EdgeS002G036082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082P01AtanReduced q11EdgeS002G036082P01AtanRatio q11EdgeS002G036082P01AtanIndex q11EdgeS002G036082P01AtanSeries q11EdgeS002G036082P01AtanShifted
    q11EdgeS002G036082P01AtanIndex_exact q11EdgeS002G036082P01AtanRatio_exact q11EdgeS002G036082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P01AtanSeries.lo = N3.frac (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_60b6aa9cbed47299
  have hBridge5 : q11EdgeS002G036082P01AtanSeries.hi = N3.frac (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4384bf277355f880
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G036082P01AtanSeries.lo) = N3.frac (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G036082P01AtanSeries.hi) = N3.frac (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G036082P01AtanShifted.lo = N3.frac (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_97e58309f95e3cd9
  have hBridge17 : q11EdgeS002G036082P01AtanShifted.hi = N3.frac (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7be4fbc3b678933e
  have hInt18 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G036082P01AtanSeries.lo) = q11EdgeS002G036082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G036082P01AtanSeries.hi) = q11EdgeS002G036082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G036082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9226c04d621e862b : q11EdgeS002G036082P01AtanPositive.lo = N3.frac (9227702515908271339904356835898661004607323254174491507375835504794246912670013756164824664141080343364912208806716719698744068777110352706869636350090866149955528009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_123a182c66c357d4 : q11EdgeS002G036082P01AtanPositive.hi = N3.frac (9227702515914093720962782381477093604878322675445162535518424618293105474946289455801086083797688176658232388999540795595983070767393746141766331836676871397039086263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P01AtanPositive_exact : atanP q11EdgeS002G036082P01AtanMagnitude = q11EdgeS002G036082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082P01AtanMagnitude q11EdgeS002G036082P01AtanReduced q11EdgeS002G036082P01AtanShifted q11EdgeS002G036082P01AtanPositive
    q11EdgeS002G036082P01AtanReduced_exact q11EdgeS002G036082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P01AtanMagnitude = N3.frac (723994383487307075641) (73274234925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73274234925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73274234924999999999 rfl
  have hInt7 : (1 : Int) * 73274234925000000000 < (723994383487307075641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650720148562307075640 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082P01AtanShifted.lo = N3.frac (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_97e58309f95e3cd9
  have hBridge24 : q11EdgeS002G036082P01AtanShifted.hi = N3.frac (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7be4fbc3b678933e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (33197562888870230047033363194031783192389838739659780325231793849471448942343473240799166266981183846617298510080774160772531954839085298196353834251011 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9227702515908271339904356835898661004607323254174491507375835504794246912670013756164824664141080343364912208806716719698744068777110352706869636350090866149955528009 : Int) * 100000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P01AtanShifted.hi) = N3.frac (9227702515908271339904356835898661004607323254174491507375835504794246912670013756164824664141080343364912208806716719698744068777110352706869636350090866149955528009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (33197562888564969596643027931400793027234076445735085667489781139278674552498458898592248312140704385876117434608894973126520565131606653050616422632701 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9227702515914093720962782381477093604878322675445162535518424618293105474946289455801086083797688176658232388999540795595983070767393746141766331836676871397039086263 : Int) * 200000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P01AtanShifted.lo) = N3.frac (9227702515914093720962782381477093604878322675445162535518424618293105474946289455801086083797688176658232388999540795595983070767393746141766331836676871397039086263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082P01AtanPositive.lo = N3.frac (9227702515908271339904356835898661004607323254174491507375835504794246912670013756164824664141080343364912208806716719698744068777110352706869636350090866149955528009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9226c04d621e862b
  have hBridge46 : q11EdgeS002G036082P01AtanPositive.hi = N3.frac (9227702515914093720962782381477093604878322675445162535518424618293105474946289455801086083797688176658232388999540795595983070767393746141766331836676871397039086263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_123a182c66c357d4
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9227702515908271339904356835898661004607323254174491507375835504794246912670013756164824664141080343364912208806716719698744068777110352706869636350090866149955528009 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9227702515908271339904356835898661004607323254174491507375835504794246912670013756164824664141080343364912208806716719698744068777110352706869636350090866149955528009 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P01AtanShifted.hi) = q11EdgeS002G036082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9227702515914093720962782381477093604878322675445162535518424618293105474946289455801086083797688176658232388999540795595983070767393746141766331836676871397039086263 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9227702515914093720962782381477093604878322675445162535518424618293105474946289455801086083797688176658232388999540795595983070767393746141766331836676871397039086263 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P01AtanShifted.lo) = q11EdgeS002G036082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082P01AtanValue_exact : atanI q11EdgeS002G036082P01AtanArgument = q11EdgeS002G036082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082P01AtanArgument q11EdgeS002G036082P01AtanMagnitude q11EdgeS002G036082P01AtanPositive q11EdgeS002G036082P01AtanValue
    q11EdgeS002G036082P01AtanMagnitude_exact q11EdgeS002G036082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P01AtanArgument = N3.frac (723994383487307075641) (73274234925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73274234925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73274234924999999999 rfl
  have hInt7 : (0 : Int) * 73274234925000000000 ≤ (723994383487307075641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 723994383487307075641 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P01AtanPositive.lo = N3.frac (9227702515908271339904356835898661004607323254174491507375835504794246912670013756164824664141080343364912208806716719698744068777110352706869636350090866149955528009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9226c04d621e862b
  have hBridge10 : q11EdgeS002G036082P01AtanPositive.hi = N3.frac (9227702515914093720962782381477093604878322675445162535518424618293105474946289455801086083797688176658232388999540795595983070767393746141766331836676871397039086263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_123a182c66c357d4
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1616206764548 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9227702515908271339904356835898661004607323254174491507375835504794246912670013756164824664141080343364912208806716719698744068777110352706869636350090866149955528009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 395684072286842751135808408592507462624813417893416772604109274963223380192089475902921840214951682611357462341712712170116540348794702527966807647340711185150377984 rfl
  have hInt13 : (9227702515908271339904356835898661004607323254174491507375835504794246912670013756164824664141080343364912208806716719698744068777110352706869636350090866149955528009 : Int) * 1099511627776 < ((1616206764548 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5881957153114222876658122270694687905341508159621923651076726673533422600840782950807756213914289203142857006960240918558698373243774083705151093152659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS002G036082P01AtanPositive.lo) = N3.frac (1616206764548) 1099511627776 := root129_rdn_cert (1616206764548 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1616206764550 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9227702515914093720962782381477093604878322675445162535518424618293105474946289455801086083797688176658232388999540795595983070767393746141766331836676871397039086263 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 519818521967398501985185531976224502327952281239738363190065852849539733178261690897765524896628988218776237215981863891499277900523453154419909089460923726810841087 rfl
  have hInt17 : (9227702515914093720962782381477093604878322675445162535518424618293105474946289455801086083797688176658232388999540795595983070767393746141766331836676871397039086263 : Int) * 1099511627776 ≤ (1616206764550 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5757822703433667125808745147310970865638369296275602060490770095647106247854610735812912529232611897535438232085971766837315635692045333078697991710539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS002G036082P01AtanPositive.hi) = N3.frac (1616206764550) 1099511627776 := root129_rup_cert (1616206764550 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082P01AtanValue.lo = N3.frac (404051691137) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G036082P01AtanValue.hi = N3.frac (808103382275) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1616206764548 : Int) * 274877906944 = (404051691137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082P01AtanPositive.lo) = q11EdgeS002G036082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1616206764550 : Int) * 549755813888 = (808103382275 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082P01AtanPositive.hi) = q11EdgeS002G036082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082P01 : EV := ⟨⟨((-163053788315 : Rat) / 549755813888), ((-326107576627 : Rat) / 1099511627776)⟩, ⟨((1547559156615 : Rat) / 2199023255552), ((1547559156617 : Rat) / 2199023255552)⟩, ⟨((404051691137 : Rat) / 274877906944), ((808103382275 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G036082P01AtU_exact : edge q11EdgeS002G036082P01U q11EdgeS002G036082Y = q11EdgeS002G036082P01 := by
  refine q11Edge082_exact q11EdgeS002G036082P01U q11EdgeS002G036082Y q11EdgeS002G036082P01LogArgument q11EdgeS002G036082P01AtanArgument q11EdgeS002G036082P01LogValue q11EdgeS002G036082P01AtanValue q11EdgeS002G036082P01
    q11EdgeS002G036082P01LogArgument_exact q11EdgeS002G036082P01AtanArgument_exact q11EdgeS002G036082P01LogValue_exact q11EdgeS002G036082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P01U = N3.frac (5067960684411149529487) (2520067242172221002500) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (2520067242172221002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2520067242172221002499 rfl
  have hInt18 : (0 : Int) * 2520067242172221002500 ≤ (5067960684411149529487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5067960684411149529487 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082P01LogValue.lo = N3.frac (1547559156615) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G036082P01LogValue.hi = N3.frac (1547559156617) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1547559156615 : Int) * (2199023255552 : Int) = (1547559156615 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.lo) = N3.frac (1547559156615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1547559156617 : Int) * (2199023255552 : Int) = (1547559156617 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.hi) = N3.frac (1547559156617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082P01AtanValue.lo = N3.frac (404051691137) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G036082P01AtanValue.hi = N3.frac (808103382275) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1547559156615 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-651464098937 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.lo) - (1 : Rat)) = N3.frac (-651464098937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5067960684411149529487 : Int) * (-651464098937 : Int) * (5541686471091507817175979130880000 : Int) = (-3301594440718051350663619966855319 : Int) * 2520067242172221002500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3301594440718051350663619966855319) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164721277770120241084366848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (404051691137 : Int) * (2164721277770120241084366848 : Int) = (647643905523476714118984375 : Int) * 1008026896868888401 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082P01AtanValue.lo) = N3.frac (647643905523476714118984375) (2164721277770120241084366848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164721277770120241084366848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3301594440718051350663619966855319 : Int) * 2164721277770120241084366848 + (647643905523476714118984375 : Int) * 5541686471091507817175979130880000) * (5541686471091507817175979130880000 : Int) = (-1643626042577950962519019966855319 : Int) * 5541686471091507817175979130880000 * 2164721277770120241084366848 := rfl
  have hBridge57 : ((q11EdgeS002G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P01AtanValue.lo)) = N3.frac (-1643626042577950962519019966855319) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1547559156617 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-651464098935 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.hi) - (1 : Rat)) = N3.frac (-651464098935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1108337294218301563435195826176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5067960684411149529487 : Int) * (-651464098935 : Int) * (1108337294218301563435195826176000 : Int) = (-660318888141583085858959533559269 : Int) * 2520067242172221002500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.hi) - (1 : Rat))) = N3.frac (-660318888141583085858959533559269) (1108337294218301563435195826176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (808103382275 : Int) * (4329442555540240482168733696 : Int) = (1295287811048556302126953125 : Int) * 1008026896868888401 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082P01AtanValue.hi) = N3.frac (1295287811048556302126953125) (4329442555540240482168733696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1108337294218301563435195826176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1108337294218301563435195826176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-660318888141583085858959533559269 : Int) * 4329442555540240482168733696 + (1295287811048556302126953125 : Int) * 1108337294218301563435195826176000) * (1108337294218301563435195826176000 : Int) = (-328725208513152672514459533559269 : Int) * 1108337294218301563435195826176000 * 4329442555540240482168733696 := rfl
  have hBridge77 : ((q11EdgeS002G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P01AtanValue.hi)) = N3.frac (-328725208513152672514459533559269) (1108337294218301563435195826176000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5541686471091507817175979130880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-326107576630 : Int) * 5541686471091507817175979130880000 ≤ (-1643626042577950962519019966855319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1000219065966035501393037760659456 rfl
  have hInt80 : (-1643626042577950962519019966855319 : Int) * 1099511627776 < ((-326107576630 : Int)+1) * 5541686471091507817175979130880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4541467405125472315782941370220543 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P01AtanValue.lo))) = N3.frac (-326107576630) 1099511627776 := root129_rdn_cert (-326107576630 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1108337294218301563435195826176000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-326107576627 : Int)-1) * 1108337294218301563435195826176000 < (-328725208513152672514459533559269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663450795977269156242131051872255 rfl
  have hInt84 : (-328725208513152672514459533559269 : Int) * 1099511627776 ≤ (-326107576627 : Int) * 1108337294218301563435195826176000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 444886498241032407193064774303744 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P01AtanValue.hi))) = N3.frac (-326107576627) 1099511627776 := root129_rup_cert (-326107576627 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082P01.g.lo = N3.frac (-163053788315) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-326107576630 : Int) * 549755813888 = (-163053788315 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P01AtanValue.lo))) = q11EdgeS002G036082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082P01.g.hi = N3.frac (-326107576627) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-326107576627 : Int) * 1099511627776 = (-326107576627 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P01AtanValue.hi))) = q11EdgeS002G036082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082P01.l.lo = N3.frac (1547559156615) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1547559156615 : Int) * 2199023255552 = (1547559156615 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.lo) = q11EdgeS002G036082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082P01.l.hi = N3.frac (1547559156617) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1547559156617 : Int) * 2199023255552 = (1547559156617 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P01LogValue.hi) = q11EdgeS002G036082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082P01.a.lo = N3.frac (404051691137) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (404051691137 : Int) * 274877906944 = (404051691137 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G036082P01AtanValue.lo = q11EdgeS002G036082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082P01.a.hi = N3.frac (808103382275) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (808103382275 : Int) * 549755813888 = (808103382275 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G036082P01AtanValue.hi = q11EdgeS002G036082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082P01_exact : edge (q11EdgeS002G036082X - pinnedEdge 1) q11EdgeS002G036082Y = q11EdgeS002G036082P01 := by
  rw [q11EdgeS002G036082P01U_exact]
  exact q11EdgeS002G036082P01AtU_exact

end Li2Lean.P0.Q11Data
end
