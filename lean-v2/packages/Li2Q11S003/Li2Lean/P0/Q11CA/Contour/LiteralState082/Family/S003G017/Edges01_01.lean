/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G017.Coordinates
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
def q11EdgeS003G017082P01U : Rat := ((5056983481478996952367 : Rat) / 2540968237854156602500)
def q11EdgeS003G017082P01LogArgument : Rat := ((26110185772278893310293588779430874066902689 : Rat) / 6456519585783657762482253086594343006250000)
def q11EdgeS003G017082P01AtanArgument : Rat := ((722426211639856707481 : Rat) / 104696240925000000000)
theorem q11EdgeS003G017082P01U_exact : q11EdgeS003G017082X - pinnedEdge 1 = q11EdgeS003G017082P01U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 32 - (12 : Int) * 5081936475708313205000) * (2540968237854156602500 : Int) = (5056983481478996952367 : Int) * 5081936475708313205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G017082X - pinnedEdge 1) = N3.frac (5056983481478996952367) (2540968237854156602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082P01U = N3.frac (5056983481478996952367) (2540968237854156602500) := rfl
  have hInt9 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5056983481478996952367 : Int) * 2540968237854156602500 = (5056983481478996952367 : Int) * 2540968237854156602500 := rfl
  have hBridge12 : (q11EdgeS003G017082X - pinnedEdge 1) = q11EdgeS003G017082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082P01LogArgument_exact : q11EdgeS003G017082P01U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082P01LogArgument := by
  have hBridge1 : q11EdgeS003G017082P01U = N3.frac (5056983481478996952367) (2540968237854156602500) := rfl
  have hInt2 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5056983481478996952367 : Int) * (5056983481478996952367 : Int) * (6456519585783657762482253086594343006250000 : Int) = (25573081931951436712367963779430874066902689 : Int) * 2540968237854156602500 * 2540968237854156602500 := rfl
  have hBridge6 : (q11EdgeS003G017082P01U * q11EdgeS003G017082P01U) = N3.frac (25573081931951436712367963779430874066902689) (6456519585783657762482253086594343006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01U ^ 2) = (q11EdgeS003G017082P01U * q11EdgeS003G017082P01U) := pow_two q11EdgeS003G017082P01U
  have hBridge8 : (q11EdgeS003G017082P01U ^ 2) = N3.frac (25573081931951436712367963779430874066902689) (6456519585783657762482253086594343006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt10 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293149474590000000 : Int) * (293149474590000000 : Int) * (1033043133725385241997160493855094881 : Int) = (85936614452393055668100000000000000 : Int) * 1016387295141662641 * 1016387295141662641 := rfl
  have hBridge14 : (q11EdgeS003G017082Y * q11EdgeS003G017082Y) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G017082Y ^ 2) = (q11EdgeS003G017082Y * q11EdgeS003G017082Y) := pow_two q11EdgeS003G017082Y
  have hBridge16 : (q11EdgeS003G017082Y ^ 2) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := hBridge15.trans hBridge14
  have hInt17 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25573081931951436712367963779430874066902689 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 6456519585783657762482253086594343006250000) * (6456519585783657762482253086594343006250000 : Int) = (26110185772278893310293588779430874066902689 : Int) * 6456519585783657762482253086594343006250000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082P01U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (26110185772278893310293588779430874066902689) (6456519585783657762482253086594343006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082P01LogArgument = N3.frac (26110185772278893310293588779430874066902689) (6456519585783657762482253086594343006250000) := rfl
  have hInt23 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26110185772278893310293588779430874066902689 : Int) * 6456519585783657762482253086594343006250000 = (26110185772278893310293588779430874066902689 : Int) * 6456519585783657762482253086594343006250000 := rfl
  have hBridge26 : ((q11EdgeS003G017082P01U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082P01AtanArgument_exact : q11EdgeS003G017082P01U / q11EdgeS003G017082Y = q11EdgeS003G017082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G017082P01U = N3.frac (5056983481478996952367) (2540968237854156602500) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (104696240925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5056983481478996952367 : Int) * 1016387295141662641 * (104696240925000000000 : Int) = (722426211639856707481 : Int) * 2540968237854156602500 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082P01U / q11EdgeS003G017082Y) = N3.frac (722426211639856707481) (104696240925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082P01AtanArgument = N3.frac (722426211639856707481) (104696240925000000000) := rfl
  have hInt10 : (104696240925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (104696240925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (722426211639856707481 : Int) * 104696240925000000000 = (722426211639856707481 : Int) * 104696240925000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082P01U / q11EdgeS003G017082Y) = q11EdgeS003G017082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082P01LogK : Int := 2
def q11EdgeS003G017082P01LogDown : Rat := ((555803565655 : Rat) / 549755813888)
def q11EdgeS003G017082P01LogUp : Rat := ((1111607131311 : Rat) / 1099511627776)
def q11EdgeS003G017082P01LogY : Rat := ((6047751767 : Rat) / 1105559379543)
theorem q11EdgeS003G017082P01LogK_exact : logRed q11EdgeS003G017082P01LogArgument = q11EdgeS003G017082P01LogK := by
  have hBridge1 : q11EdgeS003G017082P01LogArgument = N3.frac (26110185772278893310293588779430874066902689) (6456519585783657762482253086594343006250000) := rfl
  have hInt2 : (6456519585783657762482253086594343006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3092050855393908535132514731012327888392209 : Int) * 26110185772278893310293588779430874066902689 + (-12504263509001614718278684860322399702959307 : Int) * 6456519585783657762482253086594343006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082P01LogArgument.num = (26110185772278893310293588779430874066902689 : Int) ∧ q11EdgeS003G017082P01LogArgument.den = (6456519585783657762482253086594343006250000 : Nat) := N3.canonical hInt2 (3092050855393908535132514731012327888392209) (-12504263509001614718278684860322399702959307) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26110185772278893310293588779430874066902689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26110185772278893310293588779430874066902689 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26110185772278893310293588779430874066902689 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6456519585783657762482253086594343006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6456519585783657762482253086594343006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6456519585783657762482253086594343006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26110185772278893310293588779430874066902689 : Int) * 1 * (25826078343134631049929012346377372025000000 : Int) = (26110185772278893310293588779430874066902689 : Int) * 6456519585783657762482253086594343006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082P01LogArgument / pow2z (2 : Int)) = N3.frac (26110185772278893310293588779430874066902689) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26110185772278893310293588779430874066902689 : Int) * 3 ≤ (4 : Int) * 25826078343134631049929012346377372025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24973756055701844268835283047216865899291933 rfl
  have hBridge42 : (q11EdgeS003G017082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt45 : (2 : Int) * 25826078343134631049929012346377372025000000 ≤ (26110185772278893310293588779430874066902689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26678400630567417831022741645537878150708067 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G017082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G017082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26110185772278893310293588779430874066902689 : Int) - (Nat.log2 6456519585783657762482253086594343006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G017082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G017082P01LogDown_exact : rdn (q11EdgeS003G017082P01LogArgument / pow2z q11EdgeS003G017082P01LogK) = q11EdgeS003G017082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G017082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P01LogArgument = N3.frac (26110185772278893310293588779430874066902689) (6456519585783657762482253086594343006250000) := rfl
  have hInt10 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26110185772278893310293588779430874066902689 : Int) * 1 * (25826078343134631049929012346377372025000000 : Int) = (26110185772278893310293588779430874066902689 : Int) * 6456519585783657762482253086594343006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P01LogArgument / pow2z q11EdgeS003G017082P01LogK) = N3.frac (26110185772278893310293588779430874066902689) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25826078343134631049929012346377372025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1111607131310 : Int) * 25826078343134631049929012346377372025000000 ≤ (26110185772278893310293588779430874066902689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12916586121898061830686784763745106231489664 rfl
  have hInt18 : (26110185772278893310293588779430874066902689 : Int) * 1099511627776 < ((1111607131310 : Int)+1) * 25826078343134631049929012346377372025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12909492221236569219242227582632265793510335 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082P01LogArgument / pow2z q11EdgeS003G017082P01LogK)) = N3.frac (1111607131310) 1099511627776 := root129_rdn_cert (1111607131310 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P01LogDown = N3.frac (555803565655) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1111607131310 : Int) * 549755813888 = (555803565655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082P01LogArgument / pow2z q11EdgeS003G017082P01LogK)) = q11EdgeS003G017082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P01LogUp_exact : rup (q11EdgeS003G017082P01LogArgument / pow2z q11EdgeS003G017082P01LogK) = q11EdgeS003G017082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G017082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P01LogArgument = N3.frac (26110185772278893310293588779430874066902689) (6456519585783657762482253086594343006250000) := rfl
  have hInt10 : (6456519585783657762482253086594343006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26110185772278893310293588779430874066902689 : Int) * 1 * (25826078343134631049929012346377372025000000 : Int) = (26110185772278893310293588779430874066902689 : Int) * 6456519585783657762482253086594343006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P01LogArgument / pow2z q11EdgeS003G017082P01LogK) = N3.frac (26110185772278893310293588779430874066902689) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25826078343134631049929012346377372025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1111607131311 : Int)-1) * 25826078343134631049929012346377372025000000 < (26110185772278893310293588779430874066902689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12916586121898061830686784763745106231489663 rfl
  have hInt18 : (26110185772278893310293588779430874066902689 : Int) * 1099511627776 ≤ (1111607131311 : Int) * 25826078343134631049929012346377372025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12909492221236569219242227582632265793510336 rfl
  have hBridge19 : (rup (q11EdgeS003G017082P01LogArgument / pow2z q11EdgeS003G017082P01LogK)) = N3.frac (1111607131311) 1099511627776 := root129_rup_cert (1111607131311 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P01LogUp = N3.frac (1111607131311) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1111607131311 : Int) * 1099511627776 = (1111607131311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082P01LogArgument / pow2z q11EdgeS003G017082P01LogK)) = q11EdgeS003G017082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P01LogY_exact : logCoordinate q11EdgeS003G017082P01LogDown = q11EdgeS003G017082P01LogY := by
  have hBridge1 : q11EdgeS003G017082P01LogDown = N3.frac (555803565655) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((555803565655 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (6047751767 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082P01LogDown - (1 : Rat)) = N3.frac (6047751767) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((555803565655 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1105559379543 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082P01LogDown + (1 : Rat)) = N3.frac (1105559379543) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6047751767 : Int) * 549755813888 * (1105559379543 : Int) = (6047751767 : Int) * 549755813888 * (1105559379543 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082P01LogDown - (1 : Rat)) / (q11EdgeS003G017082P01LogDown + (1 : Rat))) = N3.frac (6047751767) (1105559379543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082P01LogDown = ((q11EdgeS003G017082P01LogDown - (1 : Rat)) / (q11EdgeS003G017082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082P01LogDown = N3.frac (6047751767) (1105559379543) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt23 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6047751767 : Int) * 1105559379543 = (6047751767 : Int) * 1105559379543 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082P01LogDown = q11EdgeS003G017082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082P01LogH0 : Rat := ((350077776239716006306886315326398039970577177959647419526337746163680119734663255467729663036796857600759407605517514510916 : Rat) / 350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955)
def q11EdgeS003G017082P01LogH1 : Rat := ((95473447620080400468783470920659480327043178471529370099490302829355547860984262413705152969716249 : Rat) / 286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795)
def q11EdgeS003G017082P01LogH2 : Rat := ((46867435919162975603702425357433809614408680817703373118534543878942196256 : Rat) / 234332170748939339935232501511617547270114735756375412138674169132050752955)
def q11EdgeS003G017082P01LogH3 : Rat := ((5477846173768519291274502533155156458439301083997 : Rat) / 38344030758568615305011731262902799417099347316559)
def q11EdgeS003G017082P01LogH4 : Rat := ((497970597643090802236220 : Rat) / 4481625652883511465259113)
def q11EdgeS003G017082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P01LogP1 : Rat := ((36575301435251622289 : Rat) / 1222261541695503126888849)
def q11EdgeS003G017082P01LogP2 : Rat := ((1337752675079519381360942683206321599521 : Rat) / 1493923276307868128766690828424784392874000544801)
def q11EdgeS003G017082P01LogP3 : Rat := ((48928707336847642358420581097786829133178103112776615323569 : Rat) / 1825964966874851999495318193597019848858036901997730484197461058171824049)
def q11EdgeS003G017082P01LogP4 : Rat := ((1789582219682410155266215761973895631959364135671858665428491112114903907429441 : Rat) / 2231806755494434903101031988869319364383625844295941731318259340217192815281800044296444808129601)
def q11EdgeS003G017082P01LogP5 : Rat := ((65454509128050840170637183062248373954539313710287183693566135493100592869737648320750275050410449 : Rat) / 2727851565737066798646489390930456945203729045312234286202501813933814349040719889661585010391463968288599379893913719249)
def q11EdgeS003G017082P01LogP6 : Rat := ((2394018401654888306658233353033119524816513350852751168065669619776545132573524291584603341227866183054258182566897761 : Rat) / 3334148060254279359792367426082083756906964724506540287965948855448992011934867935761851598184074053174214459363307494637555913040291187814754401)
theorem q11EdgeS003G017082P01LogH6_exact : hsum (q11EdgeS003G017082P01LogY ^ 2) 6 0 = q11EdgeS003G017082P01LogH6 := by
  have hBridge1 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt2 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge6 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge8 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082P01LogH5_exact : hsum (q11EdgeS003G017082P01LogY ^ 2) 5 1 = q11EdgeS003G017082P01LogH5 := by
  have hBridge1 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt2 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge6 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge8 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36575301435251622289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1222261541695503126888849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH6)) = q11EdgeS003G017082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P01LogY ^ 2) 5 0 q11EdgeS003G017082P01LogH6 q11EdgeS003G017082P01LogH5 q11EdgeS003G017082P01LogH6_exact hBridge32
theorem q11EdgeS003G017082P01LogH4_exact : hsum (q11EdgeS003G017082P01LogY ^ 2) 4 2 = q11EdgeS003G017082P01LogH4 := by
  have hBridge1 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt2 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge6 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge8 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P01LogH4 = N3.frac (497970597643090802236220) (4481625652883511465259113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13444876958650534395777339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36575301435251622289 : Int) * (1 : Int) * (13444876958650534395777339 : Int) = (36575301435251622289 : Int) * 1222261541695503126888849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH5) = N3.frac (36575301435251622289) (13444876958650534395777339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13444876958650534395777339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4481625652883511465259113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13444876958650534395777339 + (36575301435251622289 : Int) * 9) * (4481625652883511465259113 : Int) = (497970597643090802236220 : Int) * 9 * 13444876958650534395777339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH5)) = N3.frac (497970597643090802236220) (4481625652883511465259113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4481625652883511465259113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4481625652883511465259113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (497970597643090802236220 : Int) * 4481625652883511465259113 = (497970597643090802236220 : Int) * 4481625652883511465259113 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH5)) = q11EdgeS003G017082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P01LogY ^ 2) 4 1 q11EdgeS003G017082P01LogH5 q11EdgeS003G017082P01LogH4 q11EdgeS003G017082P01LogH5_exact hBridge32
theorem q11EdgeS003G017082P01LogH3_exact : hsum (q11EdgeS003G017082P01LogY ^ 2) 3 3 = q11EdgeS003G017082P01LogH3 := by
  have hBridge1 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt2 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge6 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge8 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P01LogH3 = N3.frac (5477846173768519291274502533155156458439301083997) (38344030758568615305011731262902799417099347316559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P01LogH4 = N3.frac (497970597643090802236220) (4481625652883511465259113) := rfl
  have hInt19 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4481625652883511465259113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5477718679795516472144533037557542773871335330937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36575301435251622289 : Int) * (497970597643090802236220 : Int) * (5477718679795516472144533037557542773871335330937 : Int) = (18213424714688447138499371087669223995107580 : Int) * 1222261541695503126888849 * 4481625652883511465259113 := rfl
  have hBridge23 : ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH4) = N3.frac (18213424714688447138499371087669223995107580) (5477718679795516472144533037557542773871335330937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5477718679795516472144533037557542773871335330937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38344030758568615305011731262902799417099347316559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5477718679795516472144533037557542773871335330937 + (18213424714688447138499371087669223995107580 : Int) * 7) * (38344030758568615305011731262902799417099347316559 : Int) = (5477846173768519291274502533155156458439301083997 : Int) * 7 * 5477718679795516472144533037557542773871335330937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH4)) = N3.frac (5477846173768519291274502533155156458439301083997) (38344030758568615305011731262902799417099347316559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38344030758568615305011731262902799417099347316559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38344030758568615305011731262902799417099347316559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5477846173768519291274502533155156458439301083997 : Int) * 38344030758568615305011731262902799417099347316559 = (5477846173768519291274502533155156458439301083997 : Int) * 38344030758568615305011731262902799417099347316559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH4)) = q11EdgeS003G017082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P01LogY ^ 2) 3 2 q11EdgeS003G017082P01LogH4 q11EdgeS003G017082P01LogH3 q11EdgeS003G017082P01LogH4_exact hBridge32
theorem q11EdgeS003G017082P01LogH2_exact : hsum (q11EdgeS003G017082P01LogY ^ 2) 2 4 = q11EdgeS003G017082P01LogH2 := by
  have hBridge1 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt2 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge6 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge8 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P01LogH2 = N3.frac (46867435919162975603702425357433809614408680817703373118534543878942196256) (234332170748939339935232501511617547270114735756375412138674169132050752955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P01LogH3 = N3.frac (5477846173768519291274502533155156458439301083997) (38344030758568615305011731262902799417099347316559) := rfl
  have hInt19 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38344030758568615305011731262902799417099347316559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46866434149787867987046500302323509454022947151275082427734833826410150591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36575301435251622289 : Int) * (5477846173768519291274502533155156458439301083997 : Int) * (46866434149787867987046500302323509454022947151275082427734833826410150591 : Int) = (200353875021523331185011022060032077146733285658138159942010506409133 : Int) * 1222261541695503126888849 * 38344030758568615305011731262902799417099347316559 := rfl
  have hBridge23 : ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH3) = N3.frac (200353875021523331185011022060032077146733285658138159942010506409133) (46866434149787867987046500302323509454022947151275082427734833826410150591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46866434149787867987046500302323509454022947151275082427734833826410150591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (234332170748939339935232501511617547270114735756375412138674169132050752955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46866434149787867987046500302323509454022947151275082427734833826410150591 + (200353875021523331185011022060032077146733285658138159942010506409133 : Int) * 5) * (234332170748939339935232501511617547270114735756375412138674169132050752955 : Int) = (46867435919162975603702425357433809614408680817703373118534543878942196256 : Int) * 5 * 46866434149787867987046500302323509454022947151275082427734833826410150591 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH3)) = N3.frac (46867435919162975603702425357433809614408680817703373118534543878942196256) (234332170748939339935232501511617547270114735756375412138674169132050752955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (234332170748939339935232501511617547270114735756375412138674169132050752955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (234332170748939339935232501511617547270114735756375412138674169132050752955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46867435919162975603702425357433809614408680817703373118534543878942196256 : Int) * 234332170748939339935232501511617547270114735756375412138674169132050752955 = (46867435919162975603702425357433809614408680817703373118534543878942196256 : Int) * 234332170748939339935232501511617547270114735756375412138674169132050752955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH3)) = q11EdgeS003G017082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P01LogY ^ 2) 2 3 q11EdgeS003G017082P01LogH3 q11EdgeS003G017082P01LogH2 q11EdgeS003G017082P01LogH3_exact hBridge32
theorem q11EdgeS003G017082P01LogH1_exact : hsum (q11EdgeS003G017082P01LogY ^ 2) 1 5 = q11EdgeS003G017082P01LogH1 := by
  have hBridge1 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt2 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge6 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge8 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P01LogH1 = N3.frac (95473447620080400468783470920659480327043178471529370099490302829355547860984262413705152969716249) (286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P01LogH2 = N3.frac (46867435919162975603702425357433809614408680817703373118534543878942196256) (234332170748939339935232501511617547270114735756375412138674169132050752955) := rfl
  have hInt19 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (234332170748939339935232501511617547270114735756375412138674169132050752955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36575301435251622289 : Int) * (46867435919162975603702425357433809614408680817703373118534543878942196256 : Int) * (286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 : Int) = (1714190596240725017102507916374183965850687758529370875875497842299651707260518801680621949984 : Int) * 1222261541695503126888849 * 234332170748939339935232501511617547270114735756375412138674169132050752955 := rfl
  have hBridge23 : ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH2) = N3.frac (1714190596240725017102507916374183965850687758529370875875497842299651707260518801680621949984) (286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 + (1714190596240725017102507916374183965850687758529370875875497842299651707260518801680621949984 : Int) * 3) * (286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 : Int) = (95473447620080400468783470920659480327043178471529370099490302829355547860984262413705152969716249 : Int) * 3 * 286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH2)) = N3.frac (95473447620080400468783470920659480327043178471529370099490302829355547860984262413705152969716249) (286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95473447620080400468783470920659480327043178471529370099490302829355547860984262413705152969716249 : Int) * 286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 = (95473447620080400468783470920659480327043178471529370099490302829355547860984262413705152969716249 : Int) * 286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH2)) = q11EdgeS003G017082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P01LogY ^ 2) 1 4 q11EdgeS003G017082P01LogH2 q11EdgeS003G017082P01LogH1 q11EdgeS003G017082P01LogH2_exact hBridge32
theorem q11EdgeS003G017082P01LogH0_exact : hsum (q11EdgeS003G017082P01LogY ^ 2) 0 6 = q11EdgeS003G017082P01LogH0 := by
  have hBridge1 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt2 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge6 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge8 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P01LogH0 = N3.frac (350077776239716006306886315326398039970577177959647419526337746163680119734663255467729663036796857600759407605517514510916) (350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P01LogH1 = N3.frac (95473447620080400468783470920659480327043178471529370099490302829355547860984262413705152969716249) (286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795) := rfl
  have hInt19 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36575301435251622289 : Int) * (95473447620080400468783470920659480327043178471529370099490302829355547860984262413705152969716249 : Int) * (350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 : Int) = (3491970125767147253510156989398669431950477910686130350013375507278274437536294492920036558981670389153852465253873961 : Int) * 1222261541695503126888849 * 286415200288452479231299105238229318429231983351312522185843281994539744627831005684710417043298795 := rfl
  have hBridge23 : ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH1) = N3.frac (3491970125767147253510156989398669431950477910686130350013375507278274437536294492920036558981670389153852465253873961) (350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 + (3491970125767147253510156989398669431950477910686130350013375507278274437536294492920036558981670389153852465253873961 : Int) * 1) * (350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 : Int) = (350077776239716006306886315326398039970577177959647419526337746163680119734663255467729663036796857600759407605517514510916 : Int) * 1 * 350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH1)) = N3.frac (350077776239716006306886315326398039970577177959647419526337746163680119734663255467729663036796857600759407605517514510916) (350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350077776239716006306886315326398039970577177959647419526337746163680119734663255467729663036796857600759407605517514510916 : Int) * 350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 = (350077776239716006306886315326398039970577177959647419526337746163680119734663255467729663036796857600759407605517514510916 : Int) * 350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P01LogY ^ 2) * q11EdgeS003G017082P01LogH1)) = q11EdgeS003G017082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P01LogY ^ 2) 0 5 q11EdgeS003G017082P01LogH1 q11EdgeS003G017082P01LogH0 q11EdgeS003G017082P01LogH1_exact hBridge32
theorem q11EdgeS003G017082P01LogP0_exact : (q11EdgeS003G017082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P01LogP0 := by
  have hBridge1 : q11EdgeS003G017082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082P01LogP1_exact : (q11EdgeS003G017082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P01LogP1 := by
  have hBridge1 : q11EdgeS003G017082P01LogP1 = N3.frac (36575301435251622289) (1222261541695503126888849) := rfl
  have hBridge2 : q11EdgeS003G017082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt4 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge8 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge10 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (36575301435251622289 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1 * 1222261541695503126888849 := rfl
  have hBridge15 : (q11EdgeS003G017082P01LogP0 * (q11EdgeS003G017082P01LogY ^ 2)) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36575301435251622289 : Int) * 1222261541695503126888849 = (36575301435251622289 : Int) * 1222261541695503126888849 := rfl
  have hBridge19 : (q11EdgeS003G017082P01LogP0 * (q11EdgeS003G017082P01LogY ^ 2)) = q11EdgeS003G017082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P01LogY ^ 2) 0 q11EdgeS003G017082P01LogP0 q11EdgeS003G017082P01LogP1 q11EdgeS003G017082P01LogP0_exact hBridge19
theorem q11EdgeS003G017082P01LogP2_exact : (q11EdgeS003G017082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P01LogP2 := by
  have hBridge1 : q11EdgeS003G017082P01LogP2 = N3.frac (1337752675079519381360942683206321599521) (1493923276307868128766690828424784392874000544801) := rfl
  have hBridge2 : q11EdgeS003G017082P01LogP1 = N3.frac (36575301435251622289) (1222261541695503126888849) := rfl
  have hBridge3 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt4 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge8 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge10 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge9.trans hBridge8
  have hInt11 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1493923276307868128766690828424784392874000544801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36575301435251622289 : Int) * (36575301435251622289 : Int) * (1493923276307868128766690828424784392874000544801 : Int) = (1337752675079519381360942683206321599521 : Int) * 1222261541695503126888849 * 1222261541695503126888849 := rfl
  have hBridge15 : (q11EdgeS003G017082P01LogP1 * (q11EdgeS003G017082P01LogY ^ 2)) = N3.frac (1337752675079519381360942683206321599521) (1493923276307868128766690828424784392874000544801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1493923276307868128766690828424784392874000544801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1493923276307868128766690828424784392874000544801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1337752675079519381360942683206321599521 : Int) * 1493923276307868128766690828424784392874000544801 = (1337752675079519381360942683206321599521 : Int) * 1493923276307868128766690828424784392874000544801 := rfl
  have hBridge19 : (q11EdgeS003G017082P01LogP1 * (q11EdgeS003G017082P01LogY ^ 2)) = q11EdgeS003G017082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P01LogY ^ 2) 1 q11EdgeS003G017082P01LogP1 q11EdgeS003G017082P01LogP2 q11EdgeS003G017082P01LogP1_exact hBridge19
theorem q11EdgeS003G017082P01LogP3_exact : (q11EdgeS003G017082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P01LogP3 := by
  have hBridge1 : q11EdgeS003G017082P01LogP3 = N3.frac (48928707336847642358420581097786829133178103112776615323569) (1825964966874851999495318193597019848858036901997730484197461058171824049) := rfl
  have hBridge2 : q11EdgeS003G017082P01LogP2 = N3.frac (1337752675079519381360942683206321599521) (1493923276307868128766690828424784392874000544801) := rfl
  have hBridge3 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt4 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge8 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge10 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge9.trans hBridge8
  have hInt11 : (1493923276307868128766690828424784392874000544801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1825964966874851999495318193597019848858036901997730484197461058171824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1337752675079519381360942683206321599521 : Int) * (36575301435251622289 : Int) * (1825964966874851999495318193597019848858036901997730484197461058171824049 : Int) = (48928707336847642358420581097786829133178103112776615323569 : Int) * 1493923276307868128766690828424784392874000544801 * 1222261541695503126888849 := rfl
  have hBridge15 : (q11EdgeS003G017082P01LogP2 * (q11EdgeS003G017082P01LogY ^ 2)) = N3.frac (48928707336847642358420581097786829133178103112776615323569) (1825964966874851999495318193597019848858036901997730484197461058171824049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1825964966874851999495318193597019848858036901997730484197461058171824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1825964966874851999495318193597019848858036901997730484197461058171824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48928707336847642358420581097786829133178103112776615323569 : Int) * 1825964966874851999495318193597019848858036901997730484197461058171824049 = (48928707336847642358420581097786829133178103112776615323569 : Int) * 1825964966874851999495318193597019848858036901997730484197461058171824049 := rfl
  have hBridge19 : (q11EdgeS003G017082P01LogP2 * (q11EdgeS003G017082P01LogY ^ 2)) = q11EdgeS003G017082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P01LogY ^ 2) 2 q11EdgeS003G017082P01LogP2 q11EdgeS003G017082P01LogP3 q11EdgeS003G017082P01LogP2_exact hBridge19
theorem q11EdgeS003G017082P01LogP4_exact : (q11EdgeS003G017082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P01LogP4 := by
  have hBridge1 : q11EdgeS003G017082P01LogP4 = N3.frac (1789582219682410155266215761973895631959364135671858665428491112114903907429441) (2231806755494434903101031988869319364383625844295941731318259340217192815281800044296444808129601) := rfl
  have hBridge2 : q11EdgeS003G017082P01LogP3 = N3.frac (48928707336847642358420581097786829133178103112776615323569) (1825964966874851999495318193597019848858036901997730484197461058171824049) := rfl
  have hBridge3 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt4 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge8 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge10 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge9.trans hBridge8
  have hInt11 : (1825964966874851999495318193597019848858036901997730484197461058171824049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2231806755494434903101031988869319364383625844295941731318259340217192815281800044296444808129601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48928707336847642358420581097786829133178103112776615323569 : Int) * (36575301435251622289 : Int) * (2231806755494434903101031988869319364383625844295941731318259340217192815281800044296444808129601 : Int) = (1789582219682410155266215761973895631959364135671858665428491112114903907429441 : Int) * 1825964966874851999495318193597019848858036901997730484197461058171824049 * 1222261541695503126888849 := rfl
  have hBridge15 : (q11EdgeS003G017082P01LogP3 * (q11EdgeS003G017082P01LogY ^ 2)) = N3.frac (1789582219682410155266215761973895631959364135671858665428491112114903907429441) (2231806755494434903101031988869319364383625844295941731318259340217192815281800044296444808129601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2231806755494434903101031988869319364383625844295941731318259340217192815281800044296444808129601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2231806755494434903101031988869319364383625844295941731318259340217192815281800044296444808129601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1789582219682410155266215761973895631959364135671858665428491112114903907429441 : Int) * 2231806755494434903101031988869319364383625844295941731318259340217192815281800044296444808129601 = (1789582219682410155266215761973895631959364135671858665428491112114903907429441 : Int) * 2231806755494434903101031988869319364383625844295941731318259340217192815281800044296444808129601 := rfl
  have hBridge19 : (q11EdgeS003G017082P01LogP3 * (q11EdgeS003G017082P01LogY ^ 2)) = q11EdgeS003G017082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P01LogY ^ 2) 3 q11EdgeS003G017082P01LogP3 q11EdgeS003G017082P01LogP4 q11EdgeS003G017082P01LogP3_exact hBridge19
theorem q11EdgeS003G017082P01LogP5_exact : (q11EdgeS003G017082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P01LogP5 := by
  have hBridge1 : q11EdgeS003G017082P01LogP5 = N3.frac (65454509128050840170637183062248373954539313710287183693566135493100592869737648320750275050410449) (2727851565737066798646489390930456945203729045312234286202501813933814349040719889661585010391463968288599379893913719249) := rfl
  have hBridge2 : q11EdgeS003G017082P01LogP4 = N3.frac (1789582219682410155266215761973895631959364135671858665428491112114903907429441) (2231806755494434903101031988869319364383625844295941731318259340217192815281800044296444808129601) := rfl
  have hBridge3 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt4 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge8 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge10 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge9.trans hBridge8
  have hInt11 : (2231806755494434903101031988869319364383625844295941731318259340217192815281800044296444808129601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2727851565737066798646489390930456945203729045312234286202501813933814349040719889661585010391463968288599379893913719249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1789582219682410155266215761973895631959364135671858665428491112114903907429441 : Int) * (36575301435251622289 : Int) * (2727851565737066798646489390930456945203729045312234286202501813933814349040719889661585010391463968288599379893913719249 : Int) = (65454509128050840170637183062248373954539313710287183693566135493100592869737648320750275050410449 : Int) * 2231806755494434903101031988869319364383625844295941731318259340217192815281800044296444808129601 * 1222261541695503126888849 := rfl
  have hBridge15 : (q11EdgeS003G017082P01LogP4 * (q11EdgeS003G017082P01LogY ^ 2)) = N3.frac (65454509128050840170637183062248373954539313710287183693566135493100592869737648320750275050410449) (2727851565737066798646489390930456945203729045312234286202501813933814349040719889661585010391463968288599379893913719249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2727851565737066798646489390930456945203729045312234286202501813933814349040719889661585010391463968288599379893913719249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2727851565737066798646489390930456945203729045312234286202501813933814349040719889661585010391463968288599379893913719249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65454509128050840170637183062248373954539313710287183693566135493100592869737648320750275050410449 : Int) * 2727851565737066798646489390930456945203729045312234286202501813933814349040719889661585010391463968288599379893913719249 = (65454509128050840170637183062248373954539313710287183693566135493100592869737648320750275050410449 : Int) * 2727851565737066798646489390930456945203729045312234286202501813933814349040719889661585010391463968288599379893913719249 := rfl
  have hBridge19 : (q11EdgeS003G017082P01LogP4 * (q11EdgeS003G017082P01LogY ^ 2)) = q11EdgeS003G017082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P01LogY ^ 2) 4 q11EdgeS003G017082P01LogP4 q11EdgeS003G017082P01LogP5 q11EdgeS003G017082P01LogP4_exact hBridge19
theorem q11EdgeS003G017082P01LogP6_exact : (q11EdgeS003G017082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P01LogP6 := by
  have hBridge1 : q11EdgeS003G017082P01LogP6 = N3.frac (2394018401654888306658233353033119524816513350852751168065669619776545132573524291584603341227866183054258182566897761) (3334148060254279359792367426082083756906964724506540287965948855448992011934867935761851598184074053174214459363307494637555913040291187814754401) := rfl
  have hBridge2 : q11EdgeS003G017082P01LogP5 = N3.frac (65454509128050840170637183062248373954539313710287183693566135493100592869737648320750275050410449) (2727851565737066798646489390930456945203729045312234286202501813933814349040719889661585010391463968288599379893913719249) := rfl
  have hBridge3 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hInt4 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge8 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge10 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge9.trans hBridge8
  have hInt11 : (2727851565737066798646489390930456945203729045312234286202501813933814349040719889661585010391463968288599379893913719249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3334148060254279359792367426082083756906964724506540287965948855448992011934867935761851598184074053174214459363307494637555913040291187814754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65454509128050840170637183062248373954539313710287183693566135493100592869737648320750275050410449 : Int) * (36575301435251622289 : Int) * (3334148060254279359792367426082083756906964724506540287965948855448992011934867935761851598184074053174214459363307494637555913040291187814754401 : Int) = (2394018401654888306658233353033119524816513350852751168065669619776545132573524291584603341227866183054258182566897761 : Int) * 2727851565737066798646489390930456945203729045312234286202501813933814349040719889661585010391463968288599379893913719249 * 1222261541695503126888849 := rfl
  have hBridge15 : (q11EdgeS003G017082P01LogP5 * (q11EdgeS003G017082P01LogY ^ 2)) = N3.frac (2394018401654888306658233353033119524816513350852751168065669619776545132573524291584603341227866183054258182566897761) (3334148060254279359792367426082083756906964724506540287965948855448992011934867935761851598184074053174214459363307494637555913040291187814754401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3334148060254279359792367426082083756906964724506540287965948855448992011934867935761851598184074053174214459363307494637555913040291187814754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3334148060254279359792367426082083756906964724506540287965948855448992011934867935761851598184074053174214459363307494637555913040291187814754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2394018401654888306658233353033119524816513350852751168065669619776545132573524291584603341227866183054258182566897761 : Int) * 3334148060254279359792367426082083756906964724506540287965948855448992011934867935761851598184074053174214459363307494637555913040291187814754401 = (2394018401654888306658233353033119524816513350852751168065669619776545132573524291584603341227866183054258182566897761 : Int) * 3334148060254279359792367426082083756906964724506540287965948855448992011934867935761851598184074053174214459363307494637555913040291187814754401 := rfl
  have hBridge19 : (q11EdgeS003G017082P01LogP5 * (q11EdgeS003G017082P01LogY ^ 2)) = q11EdgeS003G017082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P01LogY ^ 2) 5 q11EdgeS003G017082P01LogP5 q11EdgeS003G017082P01LogP6 q11EdgeS003G017082P01LogP5_exact hBridge19
def q11EdgeS003G017082P01LogPositive : QI := ⟨((1536276226951 : Rat) / 1099511627776), ((1536276226953 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082P01LogPositive_exact : logPos q11EdgeS003G017082P01LogArgument q11EdgeS003G017082P01LogK = q11EdgeS003G017082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082P01LogArgument q11EdgeS003G017082P01LogK q11EdgeS003G017082P01LogDown q11EdgeS003G017082P01LogUp q11EdgeS003G017082P01LogY q11EdgeS003G017082P01LogH0 q11EdgeS003G017082P01LogP6 q11EdgeS003G017082P01LogPositive
    q11EdgeS003G017082P01LogDown_exact q11EdgeS003G017082P01LogUp_exact q11EdgeS003G017082P01LogY_exact q11EdgeS003G017082P01LogH0_exact q11EdgeS003G017082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P01LogDown = N3.frac (555803565655) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G017082P01LogUp = N3.frac (1111607131311) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082P01LogY = N3.frac (6047751767) (1105559379543) := rfl
  have hBridge7 : q11EdgeS003G017082P01LogH0 = N3.frac (350077776239716006306886315326398039970577177959647419526337746163680119734663255467729663036796857600759407605517514510916) (350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955) := rfl
  have hBridge8 : q11EdgeS003G017082P01LogP6 = N3.frac (2394018401654888306658233353033119524816513350852751168065669619776545132573524291584603341227866183054258182566897761) (3334148060254279359792367426082083756906964724506540287965948855448992011934867935761851598184074053174214459363307494637555913040291187814754401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (555803565655 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555803565654 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1105559379543 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1105559379542 rfl
  have hInt15 : (0 : Int) * 1105559379543 ≤ (6047751767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6047751767 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G017082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6047751767 : Int) * (350077776239716006306886315326398039970577177959647419526337746163680119734663255467729663036796857600759407605517514510916 : Int) * (387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565 : Int) = (2117183489841173092720654857783342927977394756015331136137399407400193915348081274404934481109102781575040087888141787332840379788572 : Int) * 1105559379543 * 350074284269590239159632805169408641301145227481736733395987732788172841460225719173236743000237875930370253753052260636955 := rfl
  have hBridge21 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogH0) = N3.frac (2117183489841173092720654857783342927977394756015331136137399407400193915348081274404934481109102781575040087888141787332840379788572) (387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2117183489841173092720654857783342927977394756015331136137399407400193915348081274404934481109102781575040087888141787332840379788572 : Int) * (387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565 : Int) = (4234366979682346185441309715566685855954789512030662272274798814800387830696162548809868962218205563150080175776283574665680759577144 : Int) * 1 * 387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogH0)) = N3.frac (4234366979682346185441309715566685855954789512030662272274798814800387830696162548809868962218205563150080175776283574665680759577144) (387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3334148060254279359792367426082083756906964724506540287965948855448992011934867935761851598184074053174214459363307494637555913040291187814754401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3686098660799218067822640992886392433674622361600838607609166966141458603399475845988517833897227855731249727380117420591818114886795188360530357590488618743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6047751767 : Int) * (2394018401654888306658233353033119524816513350852751168065669619776545132573524291584603341227866183054258182566897761 : Int) * (3686098660799218067822640992886392433674622361600838607609166966141458603399475845988517833897227855731249727380117420591818114886795188360530357590488618743 : Int) = (14478429018838866480779968625904383415731268968398816833480467415041818970676780791848208086904931658205935380493164529796093687 : Int) * 1105559379543 * 3334148060254279359792367426082083756906964724506540287965948855448992011934867935761851598184074053174214459363307494637555913040291187814754401 := rfl
  have hBridge31 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogP6) = N3.frac (14478429018838866480779968625904383415731268968398816833480467415041818970676780791848208086904931658205935380493164529796093687) (3686098660799218067822640992886392433674622361600838607609166966141458603399475845988517833897227855731249727380117420591818114886795188360530357590488618743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1105559379543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6047751767 : Int) * (6047751767 : Int) * (1222261541695503126888849 : Int) = (36575301435251622289 : Int) * 1105559379543 * 1105559379543 := rfl
  have hBridge36 : (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) = N3.frac (36575301435251622289) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G017082P01LogY ^ 2) = (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogY) := pow_two q11EdgeS003G017082P01LogY
  have hBridge38 : (q11EdgeS003G017082P01LogY ^ 2) = N3.frac (36575301435251622289) (1222261541695503126888849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1222261541695503126888849 - (36575301435251622289 : Int) * 1) * (1222261541695503126888849 : Int) = (1222224966394067875266560 : Int) * 1 * 1222261541695503126888849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G017082P01LogY ^ 2)) = N3.frac (1222224966394067875266560) (1222261541695503126888849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3686098660799218067822640992886392433674622361600838607609166966141458603399475845988517833897227855731249727380117420591818114886795188360530357590488618743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1222261541695503126888849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3685988356936223419247827720398029620243741719940343633262758225844962396066128218230006972552986272123603409725002847820755953664047537724764072594815057920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1222224966394067875266560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14478429018838866480779968625904383415731268968398816833480467415041818970676780791848208086904931658205935380493164529796093687 : Int) * 1222261541695503126888849 * (3685988356936223419247827720398029620243741719940343633262758225844962396066128218230006972552986272123603409725002847820755953664047537724764072594815057920 : Int) = (14478429018838866480779968625904383415731268968398816833480467415041818970676780791848208086904931658205935380493164529796093687 : Int) * 3686098660799218067822640992886392433674622361600838607609166966141458603399475845988517833897227855731249727380117420591818114886795188360530357590488618743 * (1222224966394067875266560 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogP6) / ((1 : Rat) - (q11EdgeS003G017082P01LogY ^ 2))) = N3.frac (14478429018838866480779968625904383415731268968398816833480467415041818970676780791848208086904931658205935380493164529796093687) (3685988356936223419247827720398029620243741719940343633262758225844962396066128218230006972552986272123603409725002847820755953664047537724764072594815057920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3685988356936223419247827720398029620243741719940343633262758225844962396066128218230006972552986272123603409725002847820755953664047537724764072594815057920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1842994178468111709623913860199014810121870859970171816631379112922481198033064109115003486276493136061801704862501423910377976832023768862382036297407528960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (14478429018838866480779968625904383415731268968398816833480467415041818970676780791848208086904931658205935380493164529796093687 : Int) * (1842994178468111709623913860199014810121870859970171816631379112922481198033064109115003486276493136061801704862501423910377976832023768862382036297407528960 : Int) = (14478429018838866480779968625904383415731268968398816833480467415041818970676780791848208086904931658205935380493164529796093687 : Int) * 1 * 3685988356936223419247827720398029620243741719940343633262758225844962396066128218230006972552986272123603409725002847820755953664047537724764072594815057920 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogP6) / ((1 : Rat) - (q11EdgeS003G017082P01LogY ^ 2)))) = N3.frac (14478429018838866480779968625904383415731268968398816833480467415041818970676780791848208086904931658205935380493164529796093687) (1842994178468111709623913860199014810121870859970171816631379112922481198033064109115003486276493136061801704862501423910377976832023768862382036297407528960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G017082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G017082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G017082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G017082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1111607131311 : Int) * 549755813888 - (555803565655 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G017082P01LogUp - q11EdgeS003G017082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1111607131310 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (555803565655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1111607131310 : Int) = (1 : Int) * 1099511627776 * (555803565655 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G017082P01LogUp - q11EdgeS003G017082P01LogDown) / q11EdgeS003G017082P01LogDown) = N3.frac (1) (1111607131310) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1842994178468111709623913860199014810121870859970171816631379112922481198033064109115003486276493136061801704862501423910377976832023768862382036297407528960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4234366979682346185441309715566685855954789512030662272274798814800387830696162548809868962218205563150080175776283574665680759577144 : Int) * 1842994178468111709623913860199014810121870859970171816631379112922481198033064109115003486276493136061801704862501423910377976832023768862382036297407528960 - (14478429018838866480779968625904383415731268968398816833480467415041818970676780791848208086904931658205935380493164529796093687 : Int) * 387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565) * (141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920 : Int) = (1552604711832721876825061297040951369663950483792626986064382706853033999470663738194335016809597791952685824694105224762277875236702116240508000582265837493 : Int) * 387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565 * 1842994178468111709623913860199014810121870859970171816631379112922481198033064109115003486276493136061801704862501423910377976832023768862382036297407528960 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogP6) / ((1 : Rat) - (q11EdgeS003G017082P01LogY ^ 2))))) = N3.frac (1552604711832721876825061297040951369663950483792626986064382706853033999470663738194335016809597791952685824694105224762277875236702116240508000582265837493) (141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G017082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (13533644842342815555671822284252561605394750234384844768582934541228394722799867286859061092690465114284394385758648838148031636816580791702596358766592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1552604711832721876825061297040951369663950483792626986064382706853033999470663738194335016809597791952685824694105224762277875236702116240508000582265837493 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920) * (13533644842342815555671822284252561605394750234384844768582934541228394722799867286859061092690465114284394385758648838148031636816580791702596358766592000000000000000000000 : Int) = (18909683454059755669567123307254259932977002255093101976084022342254376279362097747657326039293114564647997289961000699855254853424485623836807649453493969678538738472146853 : Int) * 141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogP6) / ((1 : Rat) - (q11EdgeS003G017082P01LogY ^ 2))))) + ((q11EdgeS003G017082P01LogK : Rat) * L2.lo)) = N3.frac (18909683454059755669567123307254259932977002255093101976084022342254376279362097747657326039293114564647997289961000699855254853424485623836807649453493969678538738472146853) (13533644842342815555671822284252561605394750234384844768582934541228394722799867286859061092690465114284394385758648838148031636816580791702596358766592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1842994178468111709623913860199014810121870859970171816631379112922481198033064109115003486276493136061801704862501423910377976832023768862382036297407528960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4234366979682346185441309715566685855954789512030662272274798814800387830696162548809868962218205563150080175776283574665680759577144 : Int) * 1842994178468111709623913860199014810121870859970171816631379112922481198033064109115003486276493136061801704862501423910377976832023768862382036297407528960 + (14478429018838866480779968625904383415731268968398816833480467415041818970676780791848208086904931658205935380493164529796093687 : Int) * 387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565) * (141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920 : Int) = (1552604711832721876825061299270629438565135921832742154453657752875649420604081530550326998726037913436910066638729270145637350600416164836455338170864265291 : Int) * 387027908511047989748172625814800020481116761910044455337339805186931644053410452201894572522393134414988351609487924412245491776811565 * 1842994178468111709623913860199014810121870859970171816631379112922481198033064109115003486276493136061801704862501423910377976832023768862382036297407528960 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogP6) / ((1 : Rat) - (q11EdgeS003G017082P01LogY ^ 2))))) = N3.frac (1552604711832721876825061299270629438565135921832742154453657752875649420604081530550326998726037913436910066638729270145637350600416164836455338170864265291) (141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1111607131310 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1552604711832721876825061299270629438565135921832742154453657752875649420604081530550326998726037913436910066638729270145637350600416164836455338170864265291 : Int) * 1111607131310 + (1 : Int) * 141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920) * (141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920 : Int) = (1552604711960384382529578253176929191804458400482075403321067117067393966722498112525129745821465116884480913868218452536705479777313271455707250068175874123 : Int) * 141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920 * 1111607131310 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogP6) / ((1 : Rat) - (q11EdgeS003G017082P01LogY ^ 2))))) + ((q11EdgeS003G017082P01LogUp - q11EdgeS003G017082P01LogDown) / q11EdgeS003G017082P01LogDown)) = N3.frac (1552604711960384382529578253176929191804458400482075403321067117067393966722498112525129745821465116884480913868218452536705479777313271455707250068175874123) (141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G017082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (13533644842342815555671822284252561605394750234384844768582934541228394722799867286859061092690465114284394385758648838148031636816580791702596358766592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1552604711960384382529578253176929191804458400482075403321067117067393966722498112525129745821465116884480913868218452536705479777313271455707250068175874123 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920) * (13533644842342815555671822284252561605394750234384844768582934541228394722799867286859061092690465114284394385758648838148031636816580791702596358766592000000000000000000000 : Int) = (18909683454071930514880037016858529630683471853020204703784775794808103088578889545077909462288582627786530465053763949321954936879517626714748538613463461354374045935773787 : Int) * 141910551742044601641041367235324140379384056217703229880616191695031052248545936401855268443289971476758731274412609641099104216065830202403416794900379729920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogP6) / ((1 : Rat) - (q11EdgeS003G017082P01LogY ^ 2))))) + ((q11EdgeS003G017082P01LogUp - q11EdgeS003G017082P01LogDown) / q11EdgeS003G017082P01LogDown)) + ((q11EdgeS003G017082P01LogK : Rat) * L2.hi)) = N3.frac (18909683454071930514880037016858529630683471853020204703784775794808103088578889545077909462288582627786530465053763949321954936879517626714748538613463461354374045935773787) (13533644842342815555671822284252561605394750234384844768582934541228394722799867286859061092690465114284394385758648838148031636816580791702596358766592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (13533644842342815555671822284252561605394750234384844768582934541228394722799867286859061092690465114284394385758648838148031636816580791702596358766592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1536276226951 : Int) * 13533644842342815555671822284252561605394750234384844768582934541228394722799867286859061092690465114284394385758648838148031636816580791702596358766592000000000000000000000 ≤ (18909683454059755669567123307254259932977002255093101976084022342254376279362097747657326039293114564647997289961000699855254853424485623836807649453493969678538738472146853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12854146668974906014712361725226194046467114578884207751891050891522959305358284929812300258852663410112298269908554060122996646794023877568441583029123790583741579345788928 rfl
  have hInt114 : (18909683454059755669567123307254259932977002255093101976084022342254376279362097747657326039293114564647997289961000699855254853424485623836807649453493969678538738472146853 : Int) * 1099511627776 < ((1536276226951 : Int)+1) * 13533644842342815555671822284252561605394750234384844768582934541228394722799867286859061092690465114284394385758648838148031636816580791702596358766592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679498173367909540959460559026367558927635655500637016691883649705435417441582357046760833837801704172096115850094778025034990022556914134154775737468209416258420654211071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogP6) / ((1 : Rat) - (q11EdgeS003G017082P01LogY ^ 2))))) + ((q11EdgeS003G017082P01LogK : Rat) * L2.lo))) = N3.frac (1536276226951) 1099511627776 := root129_rdn_cert (1536276226951 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (13533644842342815555671822284252561605394750234384844768582934541228394722799867286859061092690465114284394385758648838148031636816580791702596358766592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1536276226953 : Int)-1) * 13533644842342815555671822284252561605394750234384844768582934541228394722799867286859061092690465114284394385758648838148031636816580791702596358766592000000000000000000000 < (18909683454071930514880037016858529630683471853020204703784775794808103088578889545077909462288582627786530465053763949321954936879517626714748538613463461354374045935773787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12706885814554847379457679565925473904157319866324477422308264447459913436948935148302279138632753031049644103072477888812248592475746769252694275259492824409633694481907711 rfl
  have hInt118 : (18909683454071930514880037016858529630683471853020204703784775794808103088578889545077909462288582627786530465053763949321954936879517626714748538613463461354374045935773787 : Int) * 1099511627776 ≤ (1536276226953 : Int) * 13533644842342815555671822284252561605394750234384844768582934541228394722799867286859061092690465114284394385758648838148031636816580791702596358766592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 826759027787968176214142718327087701237430368060367346274670093768481285850932138556781954057712083234750282686170949335783044340834022449902083507099175590366305518092288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogP6) / ((1 : Rat) - (q11EdgeS003G017082P01LogY ^ 2))))) + ((q11EdgeS003G017082P01LogUp - q11EdgeS003G017082P01LogDown) / q11EdgeS003G017082P01LogDown)) + ((q11EdgeS003G017082P01LogK : Rat) * L2.hi))) = N3.frac (1536276226953) 1099511627776 := root129_rup_cert (1536276226953 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G017082P01LogPositive.lo = N3.frac (1536276226951) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G017082P01LogPositive.hi = N3.frac (1536276226953) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1536276226951 : Int) * 1099511627776 = (1536276226951 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogP6) / ((1 : Rat) - (q11EdgeS003G017082P01LogY ^ 2))))) + ((q11EdgeS003G017082P01LogK : Rat) * L2.lo))) = q11EdgeS003G017082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1536276226953 : Int) * 1099511627776 = (1536276226953 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P01LogY * q11EdgeS003G017082P01LogP6) / ((1 : Rat) - (q11EdgeS003G017082P01LogY ^ 2))))) + ((q11EdgeS003G017082P01LogUp - q11EdgeS003G017082P01LogDown) / q11EdgeS003G017082P01LogDown)) + ((q11EdgeS003G017082P01LogK : Rat) * L2.hi))) = q11EdgeS003G017082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G017082P01LogValue : QI := ⟨((1536276226951 : Rat) / 1099511627776), ((1536276226953 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082P01LogValue_exact : logI q11EdgeS003G017082P01LogArgument = q11EdgeS003G017082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082P01LogArgument q11EdgeS003G017082P01LogK q11EdgeS003G017082P01LogPositive q11EdgeS003G017082P01LogValue q11EdgeS003G017082P01LogK_exact q11EdgeS003G017082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P01LogArgument = N3.frac (26110185772278893310293588779430874066902689) (6456519585783657762482253086594343006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6456519585783657762482253086594343006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6456519585783657762482253086594343006249999 rfl
  have hInt7 : (0 : Int) * 6456519585783657762482253086594343006250000 < (26110185772278893310293588779430874066902689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26110185772278893310293588779430874066902688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P01LogPositive.lo = N3.frac (1536276226951) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G017082P01LogPositive.hi = N3.frac (1536276226953) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G017082P01LogValue.lo = N3.frac (1536276226951) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G017082P01LogValue.hi = N3.frac (1536276226953) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1536276226951 : Int) * 1099511627776 = (1536276226951 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G017082P01LogPositive.lo = q11EdgeS003G017082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1536276226953 : Int) * 1099511627776 = (1536276226953 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G017082P01LogPositive.hi = q11EdgeS003G017082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082P01AtanMagnitude : Rat := ((722426211639856707481 : Rat) / 104696240925000000000)
def q11EdgeS003G017082P01AtanReduced : Rat := ((104696240925000000000 : Rat) / 722426211639856707481)
def q11EdgeS003G017082P01AtanRatio : Rat := ((-303641247939856707481 : Rat) / 2994401087484426829924)
def q11EdgeS003G017082P01AtanDown : Rat := ((-13936721945 : Rat) / 137438953472)
def q11EdgeS003G017082P01AtanUp : Rat := ((-111493775559 : Rat) / 1099511627776)
def q11EdgeS003G017082P01AtanIndex : Nat := 1
theorem q11EdgeS003G017082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082P01AtanArgument = q11EdgeS003G017082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082P01AtanArgument = N3.frac (722426211639856707481) (104696240925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (104696240925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104696240924999999999 rfl
  have hInt5 : (0 : Int) * 104696240925000000000 ≤ (722426211639856707481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 722426211639856707481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082P01AtanMagnitude = N3.frac (722426211639856707481) (104696240925000000000) := rfl
  have hInt8 : (104696240925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104696240925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (722426211639856707481 : Int) * 104696240925000000000 = (722426211639856707481 : Int) * 104696240925000000000 := rfl
  have hBridge11 : q11EdgeS003G017082P01AtanArgument = q11EdgeS003G017082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082P01AtanMagnitude = q11EdgeS003G017082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G017082P01AtanMagnitude = N3.frac (722426211639856707481) (104696240925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (104696240925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104696240924999999999 rfl
  have hInt5 : (1 : Int) * 104696240925000000000 < (722426211639856707481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617729970714856707480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (104696240925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (722426211639856707481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (722426211639856707481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 104696240925000000000 * (722426211639856707481 : Int) = (104696240925000000000 : Int) * 1 * (722426211639856707481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082P01AtanMagnitude) = N3.frac (104696240925000000000) (722426211639856707481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082P01AtanReduced = N3.frac (104696240925000000000) (722426211639856707481) := rfl
  have hInt14 : (722426211639856707481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (722426211639856707481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (104696240925000000000 : Int) * 722426211639856707481 = (104696240925000000000 : Int) * 722426211639856707481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082P01AtanMagnitude) = q11EdgeS003G017082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082P01AtanIndex_exact : atIdx q11EdgeS003G017082P01AtanReduced = q11EdgeS003G017082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G017082P01AtanReduced = N3.frac (104696240925000000000) (722426211639856707481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (722426211639856707481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 722426211639856707480 rfl
  have hInt12 : (1 : Int) * 722426211639856707481 ≤ (104696240925000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115143715760143292519 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G017082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (722426211639856707481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 722426211639856707480 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (104696240925000000000 : Int) * 8 < (3 : Int) * 722426211639856707481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1329708707519570122442 rfl
  have hBridge25 : q11EdgeS003G017082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G017082P01AtanIndex]
theorem q11EdgeS003G017082P01AtanRatio_exact : (q11EdgeS003G017082P01AtanReduced - (q11EdgeS003G017082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082P01AtanReduced * ((q11EdgeS003G017082P01AtanIndex : Rat) / 4)) = q11EdgeS003G017082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G017082P01AtanReduced = N3.frac (104696240925000000000) (722426211639856707481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G017082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G017082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G017082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (722426211639856707481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2889704846559426829924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((104696240925000000000 : Int) * 4 - (1 : Int) * 722426211639856707481) * (2889704846559426829924 : Int) = (-303641247939856707481 : Int) * 722426211639856707481 * 4 := rfl
  have hBridge16 : (q11EdgeS003G017082P01AtanReduced - ((q11EdgeS003G017082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-303641247939856707481) (2889704846559426829924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (722426211639856707481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (722426211639856707481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104696240925000000000 : Int) * (1 : Int) * (722426211639856707481 : Int) = (26174060231250000000 : Int) * 722426211639856707481 * 4 := rfl
  have hBridge22 : (q11EdgeS003G017082P01AtanReduced * ((q11EdgeS003G017082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (26174060231250000000) (722426211639856707481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (722426211639856707481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (722426211639856707481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 722426211639856707481 + (26174060231250000000 : Int) * 1) * (722426211639856707481 : Int) = (748600271871106707481 : Int) * 1 * 722426211639856707481 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082P01AtanReduced * ((q11EdgeS003G017082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (748600271871106707481) (722426211639856707481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2889704846559426829924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (722426211639856707481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2994401087484426829924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (748600271871106707481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-303641247939856707481 : Int) * 722426211639856707481 * (2994401087484426829924 : Int) = (-303641247939856707481 : Int) * 2889704846559426829924 * (748600271871106707481 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082P01AtanReduced - ((q11EdgeS003G017082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P01AtanReduced * ((q11EdgeS003G017082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-303641247939856707481) (2994401087484426829924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082P01AtanRatio = N3.frac (-303641247939856707481) (2994401087484426829924) := rfl
  have hInt35 : (2994401087484426829924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2994401087484426829924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-303641247939856707481 : Int) * 2994401087484426829924 = (-303641247939856707481 : Int) * 2994401087484426829924 := rfl
  have hBridge38 : ((q11EdgeS003G017082P01AtanReduced - ((q11EdgeS003G017082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P01AtanReduced * ((q11EdgeS003G017082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082P01AtanDown_exact : rdn q11EdgeS003G017082P01AtanRatio = q11EdgeS003G017082P01AtanDown := by
  have hBridge1 : q11EdgeS003G017082P01AtanRatio = N3.frac (-303641247939856707481) (2994401087484426829924) := rfl
  have hInt2 : 0 < (2994401087484426829924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-111493775560 : Int) * 2994401087484426829924 ≤ (-303641247939856707481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2320754980162561265184 rfl
  have hInt4 : (-303641247939856707481 : Int) * 1099511627776 < ((-111493775560 : Int)+1) * 2994401087484426829924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673646107321865564739 rfl
  have hBridge5 : (rdn q11EdgeS003G017082P01AtanRatio) = N3.frac (-111493775560) 1099511627776 := root129_rdn_cert (-111493775560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111493775560 : Int) * 137438953472 = (-13936721945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082P01AtanRatio) = q11EdgeS003G017082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082P01AtanUp_exact : rup q11EdgeS003G017082P01AtanRatio = q11EdgeS003G017082P01AtanUp := by
  have hBridge1 : q11EdgeS003G017082P01AtanRatio = N3.frac (-303641247939856707481) (2994401087484426829924) := rfl
  have hInt2 : 0 < (2994401087484426829924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-111493775559 : Int)-1) * 2994401087484426829924 < (-303641247939856707481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2320754980162561265183 rfl
  have hInt4 : (-303641247939856707481 : Int) * 1099511627776 ≤ (-111493775559 : Int) * 2994401087484426829924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673646107321865564740 rfl
  have hBridge5 : (rup q11EdgeS003G017082P01AtanRatio) = N3.frac (-111493775559) 1099511627776 := root129_rup_cert (-111493775559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P01AtanUp = N3.frac (-111493775559) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111493775559 : Int) * 1099511627776 = (-111493775559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082P01AtanRatio) = q11EdgeS003G017082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082P01AtanH0 : Rat := ((1660923643033035121858590093478233316540852925148415291352693492880647093072407904247752944789324562550291100355057 : Rat) / (693 * 2 ^ 370))
def q11EdgeS003G017082P01AtanH1 : Rat := ((29229584605779602745150619680554928173079503347281189539439835641864118025820254242701410431 : Rat) / (693 * 2 ^ 296))
def q11EdgeS003G017082P01AtanH2 : Rat := ((4636777149372459003314443881327474228170296949284078654570650665651797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G017082P01AtanH3 : Rat := ((35044248540805865835632784192113696762870465119 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G017082P01AtanH4 : Rat := ((206036035279114188155399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G017082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P01AtanP1 : Rat := ((194232218572244583025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G017082P01AtanP2 : Rat := ((37726154731496193526325661701456118150625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G017082P01AtanP3 : Rat := ((7327634731698287810637144761438408298772920202689537268140625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G017082P01AtanP4 : Rat := ((1423262750824792629862611078505755977846156025456407729534287067193579570187890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G017082P01AtanP5 : Rat := ((276443481703935201269015918357368149001089617203437228006182010611459075483920770934484441607431640625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G017082P01AtanP6 : Rat := ((53694230761191038388404992251665997275535700127739168286650252769922709232081878612023087435443521722967336180644775390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G017082P01AtanH6_exact : hsum (-q11EdgeS003G017082P01AtanDown ^ 2) 6 0 = q11EdgeS003G017082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge8 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (-194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082P01AtanH5_exact : hsum (-q11EdgeS003G017082P01AtanDown ^ 2) 5 1 = q11EdgeS003G017082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge8 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (-194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-194232218572244583025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH6)) = q11EdgeS003G017082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P01AtanDown ^ 2) 5 0 q11EdgeS003G017082P01AtanH6 q11EdgeS003G017082P01AtanH5 q11EdgeS003G017082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e501dc8212818179 : q11EdgeS003G017082P01AtanH4 = N3.frac (206036035279114188155399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanH4_exact : hsum (-q11EdgeS003G017082P01AtanDown ^ 2) 4 2 = q11EdgeS003G017082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge8 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (-194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P01AtanH4 = N3.frac (206036035279114188155399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e501dc8212818179
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-194232218572244583025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-194232218572244583025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH5) = N3.frac (-194232218572244583025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-194232218572244583025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206036035279114188155399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH5)) = N3.frac (206036035279114188155399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206036035279114188155399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206036035279114188155399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH5)) = q11EdgeS003G017082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P01AtanDown ^ 2) 4 1 q11EdgeS003G017082P01AtanH5 q11EdgeS003G017082P01AtanH4 q11EdgeS003G017082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9864bccfd47a5c6a : q11EdgeS003G017082P01AtanH3 = N3.frac (35044248540805865835632784192113696762870465119) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanH3_exact : hsum (-q11EdgeS003G017082P01AtanDown ^ 2) 3 3 = q11EdgeS003G017082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge8 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (-194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P01AtanH3 = N3.frac (35044248540805865835632784192113696762870465119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9864bccfd47a5c6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P01AtanH4 = N3.frac (206036035279114188155399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e501dc8212818179
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-194232218572244583025 : Int) * (206036035279114188155399 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-40018836238091602937113364537329694657501975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH4) = N3.frac (-40018836238091602937113364537329694657501975) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-40018836238091602937113364537329694657501975 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35044248540805865835632784192113696762870465119 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH4)) = N3.frac (35044248540805865835632784192113696762870465119) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35044248540805865835632784192113696762870465119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35044248540805865835632784192113696762870465119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH4)) = q11EdgeS003G017082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P01AtanDown ^ 2) 3 2 q11EdgeS003G017082P01AtanH4 q11EdgeS003G017082P01AtanH3 q11EdgeS003G017082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4e3af1642d832c00 : q11EdgeS003G017082P01AtanH2 = N3.frac (4636777149372459003314443881327474228170296949284078654570650665651797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanH2_exact : hsum (-q11EdgeS003G017082P01AtanDown ^ 2) 2 4 = q11EdgeS003G017082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge8 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (-194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P01AtanH2 = N3.frac (4636777149372459003314443881327474228170296949284078654570650665651797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4e3af1642d832c00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P01AtanH3 = N3.frac (35044248540805865835632784192113696762870465119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9864bccfd47a5c6a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-194232218572244583025 : Int) * (35044248540805865835632784192113696762870465119 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-6806722142277868222323296499735357207467664384215105556109962004975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH3) = N3.frac (-6806722142277868222323296499735357207467664384215105556109962004975) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-6806722142277868222323296499735357207467664384215105556109962004975 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4636777149372459003314443881327474228170296949284078654570650665651797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH3)) = N3.frac (4636777149372459003314443881327474228170296949284078654570650665651797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4636777149372459003314443881327474228170296949284078654570650665651797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4636777149372459003314443881327474228170296949284078654570650665651797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH3)) = q11EdgeS003G017082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P01AtanDown ^ 2) 2 3 q11EdgeS003G017082P01AtanH3 q11EdgeS003G017082P01AtanH2 q11EdgeS003G017082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b90a88671d037091 : q11EdgeS003G017082P01AtanH1 = N3.frac (29229584605779602745150619680554928173079503347281189539439835641864118025820254242701410431) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanH1_exact : hsum (-q11EdgeS003G017082P01AtanDown ^ 2) 1 5 = q11EdgeS003G017082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge8 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (-194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P01AtanH1 = N3.frac (29229584605779602745150619680554928173079503347281189539439835641864118025820254242701410431) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b90a88671d037091
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P01AtanH2 = N3.frac (4636777149372459003314443881327474228170296949284078654570650665651797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4e3af1642d832c00
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-194232218572244583025 : Int) * (4636777149372459003314443881327474228170296949284078654570650665651797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-180122302549540125350064945855469027101071586270765079119442095689761989512919452821389185 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH2) = N3.frac (-180122302549540125350064945855469027101071586270765079119442095689761989512919452821389185) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-180122302549540125350064945855469027101071586270765079119442095689761989512919452821389185 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29229584605779602745150619680554928173079503347281189539439835641864118025820254242701410431 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH2)) = N3.frac (29229584605779602745150619680554928173079503347281189539439835641864118025820254242701410431) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29229584605779602745150619680554928173079503347281189539439835641864118025820254242701410431 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29229584605779602745150619680554928173079503347281189539439835641864118025820254242701410431 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH2)) = q11EdgeS003G017082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P01AtanDown ^ 2) 1 4 q11EdgeS003G017082P01AtanH2 q11EdgeS003G017082P01AtanH1 q11EdgeS003G017082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f6276b3341f37b7c : q11EdgeS003G017082P01AtanH0 = N3.frac (1660923643033035121858590093478233316540852925148415291352693492880647093072407904247752944789324562550291100355057) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanH0_exact : hsum (-q11EdgeS003G017082P01AtanDown ^ 2) 0 6 = q11EdgeS003G017082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge8 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (-194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P01AtanH0 = N3.frac (1660923643033035121858590093478233316540852925148415291352693492880647093072407904247752944789324562550291100355057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f6276b3341f37b7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P01AtanH1 = N3.frac (29229584605779602745150619680554928173079503347281189539439835641864118025820254242701410431) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b90a88671d037091
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-194232218572244583025 : Int) * (29229584605779602745150619680554928173079503347281189539439835641864118025820254242701410431 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-5677327065925699315077801382577496869807433398493555137062813829697461837721914704278702832455621719666980533775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH1) = N3.frac (-5677327065925699315077801382577496869807433398493555137062813829697461837721914704278702832455621719666980533775) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-5677327065925699315077801382577496869807433398493555137062813829697461837721914704278702832455621719666980533775 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1660923643033035121858590093478233316540852925148415291352693492880647093072407904247752944789324562550291100355057 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH1)) = N3.frac (1660923643033035121858590093478233316540852925148415291352693492880647093072407904247752944789324562550291100355057) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1660923643033035121858590093478233316540852925148415291352693492880647093072407904247752944789324562550291100355057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1660923643033035121858590093478233316540852925148415291352693492880647093072407904247752944789324562550291100355057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P01AtanDown ^ 2)) * q11EdgeS003G017082P01AtanH1)) = q11EdgeS003G017082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P01AtanDown ^ 2) 0 5 q11EdgeS003G017082P01AtanH1 q11EdgeS003G017082P01AtanH0 q11EdgeS003G017082P01AtanH1_exact hBridge33
theorem q11EdgeS003G017082P01AtanP0_exact : (q11EdgeS003G017082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G017082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b4c58c132bf17b5 : q11EdgeS003G017082P01AtanP1 = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanP1_exact : (q11EdgeS003G017082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G017082P01AtanP1 = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2b4c58c132bf17b5
  have hBridge2 : q11EdgeS003G017082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge10 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (194232218572244583025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P01AtanP0 * (q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194232218572244583025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (194232218572244583025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P01AtanP0 * (q11EdgeS003G017082P01AtanDown ^ 2)) = q11EdgeS003G017082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P01AtanDown ^ 2) 0 q11EdgeS003G017082P01AtanP0 q11EdgeS003G017082P01AtanP1 q11EdgeS003G017082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_728eea736f7db8ec : q11EdgeS003G017082P01AtanP2 = N3.frac (37726154731496193526325661701456118150625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanP2_exact : (q11EdgeS003G017082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G017082P01AtanP2 = N3.frac (37726154731496193526325661701456118150625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_728eea736f7db8ec
  have hBridge2 : q11EdgeS003G017082P01AtanP1 = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2b4c58c132bf17b5
  have hBridge3 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge10 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194232218572244583025 : Int) * (194232218572244583025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (37726154731496193526325661701456118150625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P01AtanP1 * (q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (37726154731496193526325661701456118150625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37726154731496193526325661701456118150625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (37726154731496193526325661701456118150625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P01AtanP1 * (q11EdgeS003G017082P01AtanDown ^ 2)) = q11EdgeS003G017082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P01AtanDown ^ 2) 1 q11EdgeS003G017082P01AtanP1 q11EdgeS003G017082P01AtanP2 q11EdgeS003G017082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e1ec1a2cd1ab5c2a : q11EdgeS003G017082P01AtanP3 = N3.frac (7327634731698287810637144761438408298772920202689537268140625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanP3_exact : (q11EdgeS003G017082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G017082P01AtanP3 = N3.frac (7327634731698287810637144761438408298772920202689537268140625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e1ec1a2cd1ab5c2a
  have hBridge2 : q11EdgeS003G017082P01AtanP2 = N3.frac (37726154731496193526325661701456118150625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_728eea736f7db8ec
  have hBridge3 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge10 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37726154731496193526325661701456118150625 : Int) * (194232218572244583025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (7327634731698287810637144761438408298772920202689537268140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P01AtanP2 * (q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (7327634731698287810637144761438408298772920202689537268140625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7327634731698287810637144761438408298772920202689537268140625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (7327634731698287810637144761438408298772920202689537268140625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P01AtanP2 * (q11EdgeS003G017082P01AtanDown ^ 2)) = q11EdgeS003G017082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P01AtanDown ^ 2) 2 q11EdgeS003G017082P01AtanP2 q11EdgeS003G017082P01AtanP3 q11EdgeS003G017082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_552c8752c38aa409 : q11EdgeS003G017082P01AtanP4 = N3.frac (1423262750824792629862611078505755977846156025456407729534287067193579570187890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanP4_exact : (q11EdgeS003G017082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G017082P01AtanP4 = N3.frac (1423262750824792629862611078505755977846156025456407729534287067193579570187890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_552c8752c38aa409
  have hBridge2 : q11EdgeS003G017082P01AtanP3 = N3.frac (7327634731698287810637144761438408298772920202689537268140625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e1ec1a2cd1ab5c2a
  have hBridge3 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge10 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7327634731698287810637144761438408298772920202689537268140625 : Int) * (194232218572244583025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1423262750824792629862611078505755977846156025456407729534287067193579570187890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P01AtanP3 * (q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (1423262750824792629862611078505755977846156025456407729534287067193579570187890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1423262750824792629862611078505755977846156025456407729534287067193579570187890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1423262750824792629862611078505755977846156025456407729534287067193579570187890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P01AtanP3 * (q11EdgeS003G017082P01AtanDown ^ 2)) = q11EdgeS003G017082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P01AtanDown ^ 2) 3 q11EdgeS003G017082P01AtanP3 q11EdgeS003G017082P01AtanP4 q11EdgeS003G017082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c7d4a5121011ae52 : q11EdgeS003G017082P01AtanP5 = N3.frac (276443481703935201269015918357368149001089617203437228006182010611459075483920770934484441607431640625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanP5_exact : (q11EdgeS003G017082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G017082P01AtanP5 = N3.frac (276443481703935201269015918357368149001089617203437228006182010611459075483920770934484441607431640625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c7d4a5121011ae52
  have hBridge2 : q11EdgeS003G017082P01AtanP4 = N3.frac (1423262750824792629862611078505755977846156025456407729534287067193579570187890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_552c8752c38aa409
  have hBridge3 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge10 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1423262750824792629862611078505755977846156025456407729534287067193579570187890625 : Int) * (194232218572244583025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (276443481703935201269015918357368149001089617203437228006182010611459075483920770934484441607431640625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P01AtanP4 * (q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (276443481703935201269015918357368149001089617203437228006182010611459075483920770934484441607431640625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276443481703935201269015918357368149001089617203437228006182010611459075483920770934484441607431640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (276443481703935201269015918357368149001089617203437228006182010611459075483920770934484441607431640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P01AtanP4 * (q11EdgeS003G017082P01AtanDown ^ 2)) = q11EdgeS003G017082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P01AtanDown ^ 2) 4 q11EdgeS003G017082P01AtanP4 q11EdgeS003G017082P01AtanP5 q11EdgeS003G017082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8d02f1f05a300925 : q11EdgeS003G017082P01AtanP6 = N3.frac (53694230761191038388404992251665997275535700127739168286650252769922709232081878612023087435443521722967336180644775390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanP6_exact : (q11EdgeS003G017082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G017082P01AtanP6 = N3.frac (53694230761191038388404992251665997275535700127739168286650252769922709232081878612023087435443521722967336180644775390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8d02f1f05a300925
  have hBridge2 : q11EdgeS003G017082P01AtanP5 = N3.frac (276443481703935201269015918357368149001089617203437228006182010611459075483920770934484441607431640625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c7d4a5121011ae52
  have hBridge3 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13936721945 : Int) * (-13936721945 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (194232218572244583025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P01AtanDown ^ 2) = (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanDown) := pow_two q11EdgeS003G017082P01AtanDown
  have hBridge10 : (q11EdgeS003G017082P01AtanDown ^ 2) = N3.frac (194232218572244583025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (276443481703935201269015918357368149001089617203437228006182010611459075483920770934484441607431640625 : Int) * (194232218572244583025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (53694230761191038388404992251665997275535700127739168286650252769922709232081878612023087435443521722967336180644775390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P01AtanP5 * (q11EdgeS003G017082P01AtanDown ^ 2)) = N3.frac (53694230761191038388404992251665997275535700127739168286650252769922709232081878612023087435443521722967336180644775390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53694230761191038388404992251665997275535700127739168286650252769922709232081878612023087435443521722967336180644775390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (53694230761191038388404992251665997275535700127739168286650252769922709232081878612023087435443521722967336180644775390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P01AtanP5 * (q11EdgeS003G017082P01AtanDown ^ 2)) = q11EdgeS003G017082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P01AtanDown ^ 2) 5 q11EdgeS003G017082P01AtanP5 q11EdgeS003G017082P01AtanP6 q11EdgeS003G017082P01AtanP5_exact hBridge19
def q11EdgeS003G017082P01AtanSeries : QI := ⟨((-5684252142082407305882555322909260857598037563650047620361332356770414549162036606032806494298087148847083344783589974825771336734719922191610624205 : Rat) / (9009 * 2 ^ 481)), ((-5684252142030213178544779660672143378519031090534167659495240712952682030465668744290603596595385502276856168072389044475181864955877857395636487987 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS003G017082P01AtanShifted : QI := ⟨((3860104430493173630355975123062211111115485021119908962689487900026120349630665561579291574947143228287476456681695470520559778642337024012623255423980973080694223 : Rat) / (4295825958251953125 * 2 ^ 481)), ((3860104430518061729764254061830743184674804379415686522856823470593636399534882538669775618870907800648889710199417088707179058059724544735315029539342583802901041 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G017082P01AtanPositive : QI := ⟨((38270187588874914869379055784037388297544797103399230872383407813144134235417114465082202185806040764756359583486526567912439529550390984155547616643407127900835279 : Rat) / (4295825958251953125 * 2 ^ 481)), ((38270187588899802968921439607381748799432233877329195345318578622489138636657286799959174638748451903850483855006276647403622716698227953776865197628727178270356017 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G017082P01AtanValue : QI := ⟨((1568865906123 : Rat) / 1099511627776), ((1568865906125 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b834687c2c7d4c97 : q11EdgeS003G017082P01AtanSeries.lo = N3.frac (-5684252142082407305882555322909260857598037563650047620361332356770414549162036606032806494298087148847083344783589974825771336734719922191610624205) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c0a02e3b007119a : q11EdgeS003G017082P01AtanSeries.hi = N3.frac (-5684252142030213178544779660672143378519031090534167659495240712952682030465668744290603596595385502276856168072389044475181864955877857395636487987) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanSeries_exact : atser q11EdgeS003G017082P01AtanRatio = q11EdgeS003G017082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082P01AtanRatio q11EdgeS003G017082P01AtanDown q11EdgeS003G017082P01AtanUp q11EdgeS003G017082P01AtanH0 q11EdgeS003G017082P01AtanP6 q11EdgeS003G017082P01AtanSeries
    q11EdgeS003G017082P01AtanDown_exact q11EdgeS003G017082P01AtanUp_exact q11EdgeS003G017082P01AtanH0_exact q11EdgeS003G017082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P01AtanDown = N3.frac (-13936721945) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G017082P01AtanUp = N3.frac (-111493775559) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082P01AtanH0 = N3.frac (1660923643033035121858590093478233316540852925148415291352693492880647093072407904247752944789324562550291100355057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f6276b3341f37b7c
  have hBridge7 : q11EdgeS003G017082P01AtanP6 = N3.frac (53694230761191038388404992251665997275535700127739168286650252769922709232081878612023087435443521722967336180644775390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8d02f1f05a300925
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-13936721945 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13936721944 rfl
  have hBridge11 : q11EdgeS003G017082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-13936721945 : Int) * (1660923643033035121858590093478233316540852925148415291352693492880647093072407904247752944789324562550291100355057 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (-23147830984827846942762361742537695642465036450933361772968652137088415607822684713121117182583753032622167144456520183625865 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanH0) = N3.frac (-23147830984827846942762361742537695642465036450933361772968652137088415607822684713121117182583753032622167144456520183625865) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G017082P01AtanDown) = N3.frac (13936721945) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13936721945) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13936721945 : Int) * (53694230761191038388404992251665997275535700127739168286650252769922709232081878612023087435443521722967336180644775390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (748321564169385199045021289061348467040268603601201769896606628318378857708609615689008303508199500004563084666984525436119384765625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G017082P01AtanDown) * q11EdgeS003G017082P01AtanP6) = N3.frac (748321564169385199045021289061348467040268603601201769896606628318378857708609615689008303508199500004563084666984525436119384765625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (748321564169385199045021289061348467040268603601201769896606628318378857708609615689008303508199500004563084666984525436119384765625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (748321564169385199045021289061348467040268603601201769896606628318378857708609615689008303508199500004563084666984525436119384765625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G017082P01AtanDown) * q11EdgeS003G017082P01AtanP6) / (13 : Rat)) = N3.frac (748321564169385199045021289061348467040268603601201769896606628318378857708609615689008303508199500004563084666984525436119384765625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-23147830984827846942762361742537695642465036450933361772968652137088415607822684713121117182583753032622167144456520183625865 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (748321564169385199045021289061348467040268603601201769896606628318378857708609615689008303508199500004563084666984525436119384765625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-5684252142082407305882555322909260857598037563650047620361332356770414549162036606032806494298087148847083344783589974825771336734719922191610624205 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanH0) - (((-q11EdgeS003G017082P01AtanDown) * q11EdgeS003G017082P01AtanP6) / (13 : Rat))) = N3.frac (-5684252142082407305882555322909260857598037563650047620361332356770414549162036606032806494298087148847083344783589974825771336734719922191610624205) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-23147830984827846942762361742537695642465036450933361772968652137088415607822684713121117182583753032622167144456520183625865 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (748321564169385199045021289061348467040268603601201769896606628318378857708609615689008303508199500004563084666984525436119384765625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-5684252142081370132194616555023384458091398534674729808076741091117337852375187332936022361370742183338420980276583650390422896182465460724325467955 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanH0) + (((-q11EdgeS003G017082P01AtanDown) * q11EdgeS003G017082P01AtanP6) / (13 : Rat))) = N3.frac (-5684252142081370132194616555023384458091398534674729808076741091117337852375187332936022361370742183338420980276583650390422896182465460724325467955) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-111493775559 : Int) * 137438953472 - (-13936721945 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G017082P01AtanUp - q11EdgeS003G017082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-5684252142081370132194616555023384458091398534674729808076741091117337852375187332936022361370742183338420980276583650390422896182465460724325467955 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-5684252142030213178544779660672143378519031090534167659495240712952682030465668744290603596595385502276856168072389044475181864955877857395636487987 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanH0) + (((-q11EdgeS003G017082P01AtanDown) * q11EdgeS003G017082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P01AtanUp - q11EdgeS003G017082P01AtanDown)) = N3.frac (-5684252142030213178544779660672143378519031090534167659495240712952682030465668744290603596595385502276856168072389044475181864955877857395636487987) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G017082P01AtanSeries.lo = N3.frac (-5684252142082407305882555322909260857598037563650047620361332356770414549162036606032806494298087148847083344783589974825771336734719922191610624205) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b834687c2c7d4c97
  have hBridge53 : q11EdgeS003G017082P01AtanSeries.hi = N3.frac (-5684252142030213178544779660672143378519031090534167659495240712952682030465668744290603596595385502276856168072389044475181864955877857395636487987) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6c0a02e3b007119a
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-5684252142082407305882555322909260857598037563650047620361332356770414549162036606032806494298087148847083344783589974825771336734719922191610624205 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-5684252142082407305882555322909260857598037563650047620361332356770414549162036606032806494298087148847083344783589974825771336734719922191610624205 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanH0) - (((-q11EdgeS003G017082P01AtanDown) * q11EdgeS003G017082P01AtanP6) / (13 : Rat))) = q11EdgeS003G017082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-5684252142030213178544779660672143378519031090534167659495240712952682030465668744290603596595385502276856168072389044475181864955877857395636487987 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-5684252142030213178544779660672143378519031090534167659495240712952682030465668744290603596595385502276856168072389044475181864955877857395636487987 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G017082P01AtanDown * q11EdgeS003G017082P01AtanH0) + (((-q11EdgeS003G017082P01AtanDown) * q11EdgeS003G017082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P01AtanUp - q11EdgeS003G017082P01AtanDown)) = q11EdgeS003G017082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_75c39d8efad36ee5 : q11EdgeS003G017082P01AtanShifted.lo = N3.frac (3860104430493173630355975123062211111115485021119908962689487900026120349630665561579291574947143228287476456681695470520559778642337024012623255423980973080694223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6c1b800d8cc7c44 : q11EdgeS003G017082P01AtanShifted.hi = N3.frac (3860104430518061729764254061830743184674804379415686522856823470593636399534882538669775618870907800648889710199417088707179058059724544735315029539342583802901041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanShifted_exact : atanS q11EdgeS003G017082P01AtanReduced = q11EdgeS003G017082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082P01AtanReduced q11EdgeS003G017082P01AtanRatio q11EdgeS003G017082P01AtanIndex q11EdgeS003G017082P01AtanSeries q11EdgeS003G017082P01AtanShifted
    q11EdgeS003G017082P01AtanIndex_exact q11EdgeS003G017082P01AtanRatio_exact q11EdgeS003G017082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G017082P01AtanSeries.lo = N3.frac (-5684252142082407305882555322909260857598037563650047620361332356770414549162036606032806494298087148847083344783589974825771336734719922191610624205) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b834687c2c7d4c97
  have hBridge9 : q11EdgeS003G017082P01AtanSeries.hi = N3.frac (-5684252142030213178544779660672143378519031090534167659495240712952682030465668744290603596595385502276856168072389044475181864955877857395636487987) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6c0a02e3b007119a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-5684252142082407305882555322909260857598037563650047620361332356770414549162036606032806494298087148847083344783589974825771336734719922191610624205 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (3860104430493173630355975123062211111115485021119908962689487900026120349630665561579291574947143228287476456681695470520559778642337024012623255423980973080694223 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G017082P01AtanSeries.lo) = N3.frac (3860104430493173630355975123062211111115485021119908962689487900026120349630665561579291574947143228287476456681695470520559778642337024012623255423980973080694223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-5684252142030213178544779660672143378519031090534167659495240712952682030465668744290603596595385502276856168072389044475181864955877857395636487987 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (3860104430518061729764254061830743184674804379415686522856823470593636399534882538669775618870907800648889710199417088707179058059724544735315029539342583802901041 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G017082P01AtanSeries.hi) = N3.frac (3860104430518061729764254061830743184674804379415686522856823470593636399534882538669775618870907800648889710199417088707179058059724544735315029539342583802901041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G017082P01AtanShifted.lo = N3.frac (3860104430493173630355975123062211111115485021119908962689487900026120349630665561579291574947143228287476456681695470520559778642337024012623255423980973080694223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_75c39d8efad36ee5
  have hBridge21 : q11EdgeS003G017082P01AtanShifted.hi = N3.frac (3860104430518061729764254061830743184674804379415686522856823470593636399534882538669775618870907800648889710199417088707179058059724544735315029539342583802901041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a6c1b800d8cc7c44
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3860104430493173630355975123062211111115485021119908962689487900026120349630665561579291574947143228287476456681695470520559778642337024012623255423980973080694223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3860104430493173630355975123062211111115485021119908962689487900026120349630665561579291574947143228287476456681695470520559778642337024012623255423980973080694223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G017082P01AtanSeries.lo) = q11EdgeS003G017082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3860104430518061729764254061830743184674804379415686522856823470593636399534882538669775618870907800648889710199417088707179058059724544735315029539342583802901041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3860104430518061729764254061830743184674804379415686522856823470593636399534882538669775618870907800648889710199417088707179058059724544735315029539342583802901041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G017082P01AtanSeries.hi) = q11EdgeS003G017082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G017082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4fb1dbf8cb82baf0 : q11EdgeS003G017082P01AtanPositive.lo = N3.frac (38270187588874914869379055784037388297544797103399230872383407813144134235417114465082202185806040764756359583486526567912439529550390984155547616643407127900835279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ce0220b77a57784 : q11EdgeS003G017082P01AtanPositive.hi = N3.frac (38270187588899802968921439607381748799432233877329195345318578622489138636657286799959174638748451903850483855006276647403622716698227953776865197628727178270356017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G017082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P01AtanPositive_exact : atanP q11EdgeS003G017082P01AtanMagnitude = q11EdgeS003G017082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082P01AtanMagnitude q11EdgeS003G017082P01AtanReduced q11EdgeS003G017082P01AtanShifted q11EdgeS003G017082P01AtanPositive
    q11EdgeS003G017082P01AtanReduced_exact q11EdgeS003G017082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P01AtanMagnitude = N3.frac (722426211639856707481) (104696240925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (104696240925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104696240924999999999 rfl
  have hInt7 : (1 : Int) * 104696240925000000000 < (722426211639856707481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617729970714856707480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082P01AtanShifted.lo = N3.frac (3860104430493173630355975123062211111115485021119908962689487900026120349630665561579291574947143228287476456681695470520559778642337024012623255423980973080694223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_75c39d8efad36ee5
  have hBridge24 : q11EdgeS003G017082P01AtanShifted.hi = N3.frac (3860104430518061729764254061830743184674804379415686522856823470593636399534882538669775618870907800648889710199417088707179058059724544735315029539342583802901041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a6c1b800d8cc7c44
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (3860104430518061729764254061830743184674804379415686522856823470593636399534882538669775618870907800648889710199417088707179058059724544735315029539342583802901041 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (38270187588874914869379055784037388297544797103399230872383407813144134235417114465082202185806040764756359583486526567912439529550390984155547616643407127900835279 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P01AtanShifted.hi) = N3.frac (38270187588874914869379055784037388297544797103399230872383407813144134235417114465082202185806040764756359583486526567912439529550390984155547616643407127900835279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (3860104430493173630355975123062211111115485021119908962689487900026120349630665561579291574947143228287476456681695470520559778642337024012623255423980973080694223 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (38270187588899802968921439607381748799432233877329195345318578622489138636657286799959174638748451903850483855006276647403622716698227953776865197628727178270356017 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P01AtanShifted.lo) = N3.frac (38270187588899802968921439607381748799432233877329195345318578622489138636657286799959174638748451903850483855006276647403622716698227953776865197628727178270356017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082P01AtanPositive.lo = N3.frac (38270187588874914869379055784037388297544797103399230872383407813144134235417114465082202185806040764756359583486526567912439529550390984155547616643407127900835279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4fb1dbf8cb82baf0
  have hBridge46 : q11EdgeS003G017082P01AtanPositive.hi = N3.frac (38270187588899802968921439607381748799432233877329195345318578622489138636657286799959174638748451903850483855006276647403622716698227953776865197628727178270356017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4ce0220b77a57784
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (38270187588874914869379055784037388297544797103399230872383407813144134235417114465082202185806040764756359583486526567912439529550390984155547616643407127900835279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (38270187588874914869379055784037388297544797103399230872383407813144134235417114465082202185806040764756359583486526567912439529550390984155547616643407127900835279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P01AtanShifted.hi) = q11EdgeS003G017082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (38270187588899802968921439607381748799432233877329195345318578622489138636657286799959174638748451903850483855006276647403622716698227953776865197628727178270356017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (38270187588899802968921439607381748799432233877329195345318578622489138636657286799959174638748451903850483855006276647403622716698227953776865197628727178270356017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P01AtanShifted.lo) = q11EdgeS003G017082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082P01AtanValue_exact : atanI q11EdgeS003G017082P01AtanArgument = q11EdgeS003G017082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082P01AtanArgument q11EdgeS003G017082P01AtanMagnitude q11EdgeS003G017082P01AtanPositive q11EdgeS003G017082P01AtanValue
    q11EdgeS003G017082P01AtanMagnitude_exact q11EdgeS003G017082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P01AtanArgument = N3.frac (722426211639856707481) (104696240925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (104696240925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104696240924999999999 rfl
  have hInt7 : (0 : Int) * 104696240925000000000 ≤ (722426211639856707481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 722426211639856707481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P01AtanPositive.lo = N3.frac (38270187588874914869379055784037388297544797103399230872383407813144134235417114465082202185806040764756359583486526567912439529550390984155547616643407127900835279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4fb1dbf8cb82baf0
  have hBridge10 : q11EdgeS003G017082P01AtanPositive.hi = N3.frac (38270187588899802968921439607381748799432233877329195345318578622489138636657286799959174638748451903850483855006276647403622716698227953776865197628727178270356017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4ce0220b77a57784
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1568865906123 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (38270187588874914869379055784037388297544797103399230872383407813144134235417114465082202185806040764756359583486526567912439529550390984155547616643407127900835279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21251574009413795935725205105695324675272300728517252688983205434602491791915878550715684547057262308580379171964824465248875479228455990043368536928423523337109504 rfl
  have hInt13 : (38270187588874914869379055784037388297544797103399230872383407813144134235417114465082202185806040764756359583486526567912439529550390984155547616643407127900835279 : Int) * 1099511627776 < ((1568865906123 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5569402905751889729898278021142057878294747026980417578207866122695190011813434795826519053348429952332402374125065314476285894763231939419415463071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS003G017082P01AtanPositive.lo) = N3.frac (1568865906123) 1099511627776 := root129_rdn_cert (1568865906123 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1568865906125 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (38270187588899802968921439607381748799432233877329195345318578622489138636657286799959174638748451903850483855006276647403622716698227953776865197628727178270356017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21795351934345668578829965598873869749722611231819135525317275458770927031529123637595513278266497903578204859931154626645583331042723839596539079050480458705928191 rfl
  have hInt17 : (38270187588899802968921439607381748799432233877329195345318578622489138636657286799959174638748451903850483855006276647403622716698227953776865197628727178270356017 : Int) * 1099511627776 ≤ (1568865906125 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5025624980820017086793517527963512803844436523678534741873796098526754772200189708946690322139194357334576686158735153079578042948964089866244920949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS003G017082P01AtanPositive.hi) = N3.frac (1568865906125) 1099511627776 := root129_rup_cert (1568865906125 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082P01AtanValue.lo = N3.frac (1568865906123) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G017082P01AtanValue.hi = N3.frac (1568865906125) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1568865906123 : Int) * 1099511627776 = (1568865906123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082P01AtanPositive.lo) = q11EdgeS003G017082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1568865906125 : Int) * 1099511627776 = (1568865906125 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082P01AtanPositive.hi) = q11EdgeS003G017082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082P01 : EV := ⟨⟨((-206995837247 : Rat) / 1099511627776), ((-51748959311 : Rat) / 274877906944)⟩, ⟨((1536276226951 : Rat) / 2199023255552), ((1536276226953 : Rat) / 2199023255552)⟩, ⟨((1568865906123 : Rat) / 1099511627776), ((1568865906125 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G017082P01AtU_exact : edge q11EdgeS003G017082P01U q11EdgeS003G017082Y = q11EdgeS003G017082P01 := by
  refine q11Edge082_exact q11EdgeS003G017082P01U q11EdgeS003G017082Y q11EdgeS003G017082P01LogArgument q11EdgeS003G017082P01AtanArgument q11EdgeS003G017082P01LogValue q11EdgeS003G017082P01AtanValue q11EdgeS003G017082P01
    q11EdgeS003G017082P01LogArgument_exact q11EdgeS003G017082P01AtanArgument_exact q11EdgeS003G017082P01LogValue_exact q11EdgeS003G017082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P01U = N3.frac (5056983481478996952367) (2540968237854156602500) := rfl
  have hBridge5 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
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
  have hInt17 : 0 < (2540968237854156602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2540968237854156602499 rfl
  have hInt18 : (0 : Int) * 2540968237854156602500 ≤ (5056983481478996952367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5056983481478996952367 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082P01LogValue.lo = N3.frac (1536276226951) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G017082P01LogValue.hi = N3.frac (1536276226953) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1536276226951 : Int) * (2199023255552 : Int) = (1536276226951 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.lo) = N3.frac (1536276226951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1536276226953 : Int) * (2199023255552 : Int) = (1536276226953 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.hi) = N3.frac (1536276226953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082P01AtanValue.lo = N3.frac (1568865906123) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G017082P01AtanValue.hi = N3.frac (1568865906125) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1536276226951 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-662747028601 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.lo) - (1 : Rat)) = N3.frac (-662747028601) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5056983481478996952367 : Int) * (-662747028601 : Int) * (5587648246660276134604785582080000 : Int) = (-3351500776034545346971163983648567 : Int) * 2540968237854156602500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3351500776034545346971163983648567) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (1568865906123 : Int) * (8730700385406681460319977472 : Int) = (3593064188141575889957578125 : Int) * 1016387295141662641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082P01AtanValue.lo) = N3.frac (3593064188141575889957578125) (8730700385406681460319977472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3351500776034545346971163983648567 : Int) * 8730700385406681460319977472 + (3593064188141575889957578125 : Int) * 5587648246660276134604785582080000) * (5587648246660276134604785582080000 : Int) = (-1051939695623936777398313983648567 : Int) * 5587648246660276134604785582080000 * 8730700385406681460319977472 := rfl
  have hBridge57 : ((q11EdgeS003G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P01AtanValue.lo)) = N3.frac (-1051939695623936777398313983648567) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1536276226953 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-662747028599 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.hi) - (1 : Rat)) = N3.frac (-662747028599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2540968237854156602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5056983481478996952367 : Int) * (-662747028599 : Int) * (5587648246660276134604785582080000 : Int) = (-3351500776024431380008205989743833 : Int) * 2540968237854156602500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3351500776024431380008205989743833) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (1568865906125 : Int) * (8730700385406681460319977472 : Int) = (3593064188146156350498046875 : Int) * 1016387295141662641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082P01AtanValue.hi) = N3.frac (3593064188146156350498046875) (8730700385406681460319977472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3351500776024431380008205989743833 : Int) * 8730700385406681460319977472 + (3593064188146156350498046875 : Int) * 5587648246660276134604785582080000) * (5587648246660276134604785582080000 : Int) = (-1051939695610891315689455989743833 : Int) * 5587648246660276134604785582080000 * 8730700385406681460319977472 := rfl
  have hBridge77 : ((q11EdgeS003G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P01AtanValue.hi)) = N3.frac (-1051939695610891315689455989743833) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5587648246660276134604785582080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-206995837247 : Int) * 5587648246660276134604785582080000 ≤ (-1051939695623936777398313983648567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1510719992198486536184890033963008 rfl
  have hInt80 : (-1051939695623936777398313983648567 : Int) * 1099511627776 < ((-206995837247 : Int)+1) * 5587648246660276134604785582080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4076928254461789598419895548116991 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P01AtanValue.lo))) = N3.frac (-206995837247) 1099511627776 := root129_rdn_cert (-206995837247 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5587648246660276134604785582080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-206995837244 : Int)-1) * 5587648246660276134604785582080000 < (-1051939695610891315689455989743833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4679060337473865743199285482094591 rfl
  have hInt84 : (-1051939695610891315689455989743833 : Int) * 1099511627776 ≤ (-206995837244 : Int) * 5587648246660276134604785582080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908587909186410391405500099985408 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P01AtanValue.hi))) = N3.frac (-206995837244) 1099511627776 := root129_rup_cert (-206995837244 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082P01.g.lo = N3.frac (-206995837247) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-206995837247 : Int) * 1099511627776 = (-206995837247 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P01AtanValue.lo))) = q11EdgeS003G017082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082P01.g.hi = N3.frac (-51748959311) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-206995837244 : Int) * 274877906944 = (-51748959311 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P01AtanValue.hi))) = q11EdgeS003G017082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082P01.l.lo = N3.frac (1536276226951) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1536276226951 : Int) * 2199023255552 = (1536276226951 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.lo) = q11EdgeS003G017082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082P01.l.hi = N3.frac (1536276226953) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1536276226953 : Int) * 2199023255552 = (1536276226953 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P01LogValue.hi) = q11EdgeS003G017082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082P01.a.lo = N3.frac (1568865906123) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1568865906123 : Int) * 1099511627776 = (1568865906123 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G017082P01AtanValue.lo = q11EdgeS003G017082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082P01.a.hi = N3.frac (1568865906125) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1568865906125 : Int) * 1099511627776 = (1568865906125 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G017082P01AtanValue.hi = q11EdgeS003G017082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082P01_exact : edge (q11EdgeS003G017082X - pinnedEdge 1) q11EdgeS003G017082Y = q11EdgeS003G017082P01 := by
  rw [q11EdgeS003G017082P01U_exact]
  exact q11EdgeS003G017082P01AtU_exact

end Li2Lean.P0.Q11Data
end
