/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G001.Coordinates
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
def q11EdgeS004G001082P02U : Rat := ((9311739826282974960229 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082P02LogArgument : Rat := ((95590891525247077209332865588424604131732441 : Rat) / 28502332419199200701929519139095086025000000)
def q11EdgeS004G001082P02AtanArgument : Rat := ((9311739826282974960229 : Rat) / 2980334365950000000000)
theorem q11EdgeS004G001082P02U_exact : q11EdgeS004G001082X - pinnedEdge 2 = q11EdgeS004G001082P02U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 32 - (16 : Int) * 5338757572619232605000) * (5338757572619232605000 : Int) = (9311739826282974960229 : Int) * 5338757572619232605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G001082X - pinnedEdge 2) = N3.frac (9311739826282974960229) (5338757572619232605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082P02U = N3.frac (9311739826282974960229) (5338757572619232605000) := rfl
  have hInt9 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9311739826282974960229 : Int) * 5338757572619232605000 = (9311739826282974960229 : Int) * 5338757572619232605000 := rfl
  have hBridge12 : (q11EdgeS004G001082X - pinnedEdge 2) = q11EdgeS004G001082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082P02LogArgument_exact : q11EdgeS004G001082P02U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082P02LogArgument := by
  have hBridge1 : q11EdgeS004G001082P02U = N3.frac (9311739826282974960229) (5338757572619232605000) := rfl
  have hInt2 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9311739826282974960229 : Int) * (9311739826282974960229 : Int) * (28502332419199200701929519139095086025000000 : Int) = (86708498592384488689930365588424604131732441 : Int) * 5338757572619232605000 * 5338757572619232605000 := rfl
  have hBridge6 : (q11EdgeS004G001082P02U * q11EdgeS004G001082P02U) = N3.frac (86708498592384488689930365588424604131732441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02U ^ 2) = (q11EdgeS004G001082P02U * q11EdgeS004G001082P02U) := pow_two q11EdgeS004G001082P02U
  have hBridge8 : (q11EdgeS004G001082P02U ^ 2) = N3.frac (86708498592384488689930365588424604131732441) (28502332419199200701929519139095086025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt10 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596066873190000000 : Int) * (596066873190000000 : Int) * (1140093296767968028077180765563803441 : Int) = (355295717314503540776100000000000000 : Int) * 1067751514523846521 * 1067751514523846521 := rfl
  have hBridge14 : (q11EdgeS004G001082Y * q11EdgeS004G001082Y) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G001082Y ^ 2) = (q11EdgeS004G001082Y * q11EdgeS004G001082Y) := pow_two q11EdgeS004G001082Y
  have hBridge16 : (q11EdgeS004G001082Y ^ 2) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := hBridge15.trans hBridge14
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((86708498592384488689930365588424604131732441 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 28502332419199200701929519139095086025000000) * (28502332419199200701929519139095086025000000 : Int) = (95590891525247077209332865588424604131732441 : Int) * 28502332419199200701929519139095086025000000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082P02U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (95590891525247077209332865588424604131732441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082P02LogArgument = N3.frac (95590891525247077209332865588424604131732441) (28502332419199200701929519139095086025000000) := rfl
  have hInt23 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95590891525247077209332865588424604131732441 : Int) * 28502332419199200701929519139095086025000000 = (95590891525247077209332865588424604131732441 : Int) * 28502332419199200701929519139095086025000000 := rfl
  have hBridge26 : ((q11EdgeS004G001082P02U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082P02AtanArgument_exact : q11EdgeS004G001082P02U / q11EdgeS004G001082Y = q11EdgeS004G001082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G001082P02U = N3.frac (9311739826282974960229) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9311739826282974960229 : Int) * 1067751514523846521 * (2980334365950000000000 : Int) = (9311739826282974960229 : Int) * 5338757572619232605000 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082P02U / q11EdgeS004G001082Y) = N3.frac (9311739826282974960229) (2980334365950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082P02AtanArgument = N3.frac (9311739826282974960229) (2980334365950000000000) := rfl
  have hInt10 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9311739826282974960229 : Int) * 2980334365950000000000 = (9311739826282974960229 : Int) * 2980334365950000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082P02U / q11EdgeS004G001082Y) = q11EdgeS004G001082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082P02LogK : Int := 2
def q11EdgeS004G001082P02LogDown : Rat := ((460941648545 : Rat) / 549755813888)
def q11EdgeS004G001082P02LogUp : Rat := ((921883297091 : Rat) / 1099511627776)
def q11EdgeS004G001082P02LogY : Rat := ((-88814165343 : Rat) / 1010697462433)
theorem q11EdgeS004G001082P02LogK_exact : logRed q11EdgeS004G001082P02LogArgument = q11EdgeS004G001082P02LogK := by
  have hBridge1 : q11EdgeS004G001082P02LogArgument = N3.frac (95590891525247077209332865588424604131732441) (28502332419199200701929519139095086025000000) := rfl
  have hInt2 : (28502332419199200701929519139095086025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9460356547201136048626838554642631467602839 : Int) * 95590891525247077209332865588424604131732441 + (31728067134762320295985179203878967284894176 : Int) * 28502332419199200701929519139095086025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082P02LogArgument.num = (95590891525247077209332865588424604131732441 : Int) ∧ q11EdgeS004G001082P02LogArgument.den = (28502332419199200701929519139095086025000000 : Nat) := N3.canonical hInt2 (-9460356547201136048626838554642631467602839) (31728067134762320295985179203878967284894176) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 95590891525247077209332865588424604131732441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (95590891525247077209332865588424604131732441 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 95590891525247077209332865588424604131732441 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28502332419199200701929519139095086025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28502332419199200701929519139095086025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28502332419199200701929519139095086025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (114009329676796802807718076556380344100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95590891525247077209332865588424604131732441 : Int) * 1 * (114009329676796802807718076556380344100000000 : Int) = (95590891525247077209332865588424604131732441 : Int) * 28502332419199200701929519139095086025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082P02LogArgument / pow2z (2 : Int)) = N3.frac (95590891525247077209332865588424604131732441) (114009329676796802807718076556380344100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (114009329676796802807718076556380344100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114009329676796802807718076556380344099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (95590891525247077209332865588424604131732441 : Int) * 3 ≤ (4 : Int) * 114009329676796802807718076556380344100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169264644131445979602873709460247564004802677 rfl
  have hBridge42 : (q11EdgeS004G001082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (114009329676796802807718076556380344100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114009329676796802807718076556380344099999999 rfl
  have hInt45 : (2 : Int) * 114009329676796802807718076556380344100000000 ≤ (95590891525247077209332865588424604131732441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58754015222147626012562443652513124195197323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G001082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G001082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 95590891525247077209332865588424604131732441 : Int) - (Nat.log2 28502332419199200701929519139095086025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G001082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G001082P02LogDown_exact : rdn (q11EdgeS004G001082P02LogArgument / pow2z q11EdgeS004G001082P02LogK) = q11EdgeS004G001082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G001082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P02LogArgument = N3.frac (95590891525247077209332865588424604131732441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (114009329676796802807718076556380344100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95590891525247077209332865588424604131732441 : Int) * 1 * (114009329676796802807718076556380344100000000 : Int) = (95590891525247077209332865588424604131732441 : Int) * 28502332419199200701929519139095086025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P02LogArgument / pow2z q11EdgeS004G001082P02LogK) = N3.frac (95590891525247077209332865588424604131732441) (114009329676796802807718076556380344100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (114009329676796802807718076556380344100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (921883297090 : Int) * 114009329676796802807718076556380344100000000 ≤ (95590891525247077209332865588424604131732441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17236620670220827154407657352822669815881216 rfl
  have hInt18 : (95590891525247077209332865588424604131732441 : Int) * 1099511627776 < ((921883297090 : Int)+1) * 114009329676796802807718076556380344100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96772709006575975653310419203557674284118783 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082P02LogArgument / pow2z q11EdgeS004G001082P02LogK)) = N3.frac (921883297090) 1099511627776 := root129_rdn_cert (921883297090 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P02LogDown = N3.frac (460941648545) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (921883297090 : Int) * 549755813888 = (460941648545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082P02LogArgument / pow2z q11EdgeS004G001082P02LogK)) = q11EdgeS004G001082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P02LogUp_exact : rup (q11EdgeS004G001082P02LogArgument / pow2z q11EdgeS004G001082P02LogK) = q11EdgeS004G001082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G001082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P02LogArgument = N3.frac (95590891525247077209332865588424604131732441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (114009329676796802807718076556380344100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95590891525247077209332865588424604131732441 : Int) * 1 * (114009329676796802807718076556380344100000000 : Int) = (95590891525247077209332865588424604131732441 : Int) * 28502332419199200701929519139095086025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P02LogArgument / pow2z q11EdgeS004G001082P02LogK) = N3.frac (95590891525247077209332865588424604131732441) (114009329676796802807718076556380344100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (114009329676796802807718076556380344100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((921883297091 : Int)-1) * 114009329676796802807718076556380344100000000 < (95590891525247077209332865588424604131732441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17236620670220827154407657352822669815881215 rfl
  have hInt18 : (95590891525247077209332865588424604131732441 : Int) * 1099511627776 ≤ (921883297091 : Int) * 114009329676796802807718076556380344100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96772709006575975653310419203557674284118784 rfl
  have hBridge19 : (rup (q11EdgeS004G001082P02LogArgument / pow2z q11EdgeS004G001082P02LogK)) = N3.frac (921883297091) 1099511627776 := root129_rup_cert (921883297091 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P02LogUp = N3.frac (921883297091) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (921883297091 : Int) * 1099511627776 = (921883297091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082P02LogArgument / pow2z q11EdgeS004G001082P02LogK)) = q11EdgeS004G001082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P02LogY_exact : logCoordinate q11EdgeS004G001082P02LogDown = q11EdgeS004G001082P02LogY := by
  have hBridge1 : q11EdgeS004G001082P02LogDown = N3.frac (460941648545) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((460941648545 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-88814165343 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082P02LogDown - (1 : Rat)) = N3.frac (-88814165343) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((460941648545 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1010697462433 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082P02LogDown + (1 : Rat)) = N3.frac (1010697462433) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-88814165343 : Int) * 549755813888 * (1010697462433 : Int) = (-88814165343 : Int) * 549755813888 * (1010697462433 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082P02LogDown - (1 : Rat)) / (q11EdgeS004G001082P02LogDown + (1 : Rat))) = N3.frac (-88814165343) (1010697462433) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082P02LogDown = ((q11EdgeS004G001082P02LogDown - (1 : Rat)) / (q11EdgeS004G001082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082P02LogDown = N3.frac (-88814165343) (1010697462433) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt23 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-88814165343 : Int) * 1010697462433 = (-88814165343 : Int) * 1010697462433 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082P02LogDown = q11EdgeS004G001082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082P02LogH0 : Rat := ((429332826103116959291450672262308709336979423936026405494798340410652808729422679365331335919565784328487107829765882838028 : Rat) / 428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865)
def q11EdgeS004G001082P02LogH1 : Rat := ((421161570431821685668698501354105989054424341529446492781373107923024933391999251722316718658016161 : Rat) / 1257625650804047211382248095289632418003673263468255084495383358466022877969965787590552562422420355)
def q11EdgeS004G001082P02LogH2 : Rat := ((82531738781239198195522704417697309571748326809024546127298632844345101408 : Rat) / 410381506474606963605522513646733531317131745787304552599756654058889760065)
def q11EdgeS004G001082P02LogH3 : Rat := ((11547668072832060891908007811902747622878258393271 : Rat) / 80348065777138918951049459254231113401967261786317)
def q11EdgeS004G001082P02LogH4 : Rat := ((11307594569943723589843220 : Rat) / 101129426696282039181669411)
def q11EdgeS004G001082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P02LogP1 : Rat := ((7887955965573742307649 : Rat) / 1021509360568505446279489)
def q11EdgeS004G001082P02LogP2 : Rat := ((62219849314830389341314769588156399763907201 : Rat) / 1043481373729076869494148821483520953272302101121)
def q11EdgeS004G001082P02LogP3 : Rat := ((490787431580015692495560096815217935869831975974475841282428480449 : Rat) / 1065925990843134970403954580900606574849692846200791045713653646906207169)
def q11EdgeS004G001082P02LogP4 : Rat := ((3871309648760199669973802903293611241652953592502415289969610276744156604212609739654401 : Rat) / 1088853377319521395136145537047300794808375119885935138091241003000885608632005010900911309456641)
def q11EdgeS004G001082P02LogP5 : Rat := ((30536720038521205972864406615245936833099444246232259746782032584242676548353377052601215673105934133478813249 : Rat) / 1112273917218521891057794477238116889097386032807107709819350197270625418421378582220216911607223189940536510335613136449)
def q11EdgeS004G001082P02LogP6 : Rat := ((240872302996908584655582041185208314110666235744546044151991435558448081263843735687840438616209066763501856645548511786731175241601 : Rat) / 1136198217954919056773788551441105676855506194930973635340744861093904308010579899325033430826195896249469089556444184642532627197587781146994561)
theorem q11EdgeS004G001082P02LogH6_exact : hsum (q11EdgeS004G001082P02LogY ^ 2) 6 0 = q11EdgeS004G001082P02LogH6 := by
  have hBridge1 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt2 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge6 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge8 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082P02LogH5_exact : hsum (q11EdgeS004G001082P02LogY ^ 2) 5 1 = q11EdgeS004G001082P02LogH5 := by
  have hBridge1 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt2 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge6 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge8 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7887955965573742307649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1021509360568505446279489 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH6)) = q11EdgeS004G001082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P02LogY ^ 2) 5 0 q11EdgeS004G001082P02LogH6 q11EdgeS004G001082P02LogH5 q11EdgeS004G001082P02LogH6_exact hBridge32
theorem q11EdgeS004G001082P02LogH4_exact : hsum (q11EdgeS004G001082P02LogY ^ 2) 4 2 = q11EdgeS004G001082P02LogH4 := by
  have hBridge1 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt2 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge6 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge8 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P02LogH4 = N3.frac (11307594569943723589843220) (101129426696282039181669411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11236602966253559909074379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7887955965573742307649 : Int) * (1 : Int) * (11236602966253559909074379 : Int) = (7887955965573742307649 : Int) * 1021509360568505446279489 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH5) = N3.frac (7887955965573742307649) (11236602966253559909074379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11236602966253559909074379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101129426696282039181669411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11236602966253559909074379 + (7887955965573742307649 : Int) * 9) * (101129426696282039181669411 : Int) = (11307594569943723589843220 : Int) * 9 * 11236602966253559909074379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH5)) = N3.frac (11307594569943723589843220) (101129426696282039181669411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101129426696282039181669411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101129426696282039181669411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11307594569943723589843220 : Int) * 101129426696282039181669411 = (11307594569943723589843220 : Int) * 101129426696282039181669411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH5)) = q11EdgeS004G001082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P02LogY ^ 2) 4 1 q11EdgeS004G001082P02LogH5 q11EdgeS004G001082P02LogH4 q11EdgeS004G001082P02LogH5_exact hBridge32
theorem q11EdgeS004G001082P02LogH3_exact : hsum (q11EdgeS004G001082P02LogY ^ 2) 3 3 = q11EdgeS004G001082P02LogH3 := by
  have hBridge1 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt2 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge6 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge8 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P02LogH3 = N3.frac (11547668072832060891908007811902747622878258393271) (80348065777138918951049459254231113401967261786317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P02LogH4 = N3.frac (11307594569943723589843220) (101129426696282039181669411) := rfl
  have hInt19 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101129426696282039181669411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11478295111019845564435637036318730485995323112331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7887955965573742307649 : Int) * (11307594569943723589843220 : Int) * (11478295111019845564435637036318730485995323112331 : Int) = (9910423116030761067481539369145305268990754420 : Int) * 1021509360568505446279489 * 101129426696282039181669411 := rfl
  have hBridge23 : ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH4) = N3.frac (9910423116030761067481539369145305268990754420) (11478295111019845564435637036318730485995323112331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11478295111019845564435637036318730485995323112331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80348065777138918951049459254231113401967261786317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11478295111019845564435637036318730485995323112331 + (9910423116030761067481539369145305268990754420 : Int) * 7) * (80348065777138918951049459254231113401967261786317 : Int) = (11547668072832060891908007811902747622878258393271 : Int) * 7 * 11478295111019845564435637036318730485995323112331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH4)) = N3.frac (11547668072832060891908007811902747622878258393271) (80348065777138918951049459254231113401967261786317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80348065777138918951049459254231113401967261786317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80348065777138918951049459254231113401967261786317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11547668072832060891908007811902747622878258393271 : Int) * 80348065777138918951049459254231113401967261786317 = (11547668072832060891908007811902747622878258393271 : Int) * 80348065777138918951049459254231113401967261786317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH4)) = q11EdgeS004G001082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P02LogY ^ 2) 3 2 q11EdgeS004G001082P02LogH4 q11EdgeS004G001082P02LogH3 q11EdgeS004G001082P02LogH4_exact hBridge32
theorem q11EdgeS004G001082P02LogH2_exact : hsum (q11EdgeS004G001082P02LogY ^ 2) 2 4 = q11EdgeS004G001082P02LogH2 := by
  have hBridge1 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt2 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge6 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge8 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P02LogH2 = N3.frac (82531738781239198195522704417697309571748326809024546127298632844345101408) (410381506474606963605522513646733531317131745787304552599756654058889760065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P02LogH3 = N3.frac (11547668072832060891908007811902747622878258393271) (80348065777138918951049459254231113401967261786317) := rfl
  have hInt19 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80348065777138918951049459254231113401967261786317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82076301294921392721104502729346706263426349157460910519951330811777952013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7887955965573742307649 : Int) * (11547668072832060891908007811902747622878258393271 : Int) * (82076301294921392721104502729346706263426349157460910519951330811777952013 : Int) = (91087497263561094883640337670120661664395530312727121469460406513429879 : Int) * 1021509360568505446279489 * 80348065777138918951049459254231113401967261786317 := rfl
  have hBridge23 : ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH3) = N3.frac (91087497263561094883640337670120661664395530312727121469460406513429879) (82076301294921392721104502729346706263426349157460910519951330811777952013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82076301294921392721104502729346706263426349157460910519951330811777952013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (410381506474606963605522513646733531317131745787304552599756654058889760065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82076301294921392721104502729346706263426349157460910519951330811777952013 + (91087497263561094883640337670120661664395530312727121469460406513429879 : Int) * 5) * (410381506474606963605522513646733531317131745787304552599756654058889760065 : Int) = (82531738781239198195522704417697309571748326809024546127298632844345101408 : Int) * 5 * 82076301294921392721104502729346706263426349157460910519951330811777952013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH3)) = N3.frac (82531738781239198195522704417697309571748326809024546127298632844345101408) (410381506474606963605522513646733531317131745787304552599756654058889760065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (410381506474606963605522513646733531317131745787304552599756654058889760065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (410381506474606963605522513646733531317131745787304552599756654058889760065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82531738781239198195522704417697309571748326809024546127298632844345101408 : Int) * 410381506474606963605522513646733531317131745787304552599756654058889760065 = (82531738781239198195522704417697309571748326809024546127298632844345101408 : Int) * 410381506474606963605522513646733531317131745787304552599756654058889760065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH3)) = q11EdgeS004G001082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P02LogY ^ 2) 2 3 q11EdgeS004G001082P02LogH3 q11EdgeS004G001082P02LogH2 q11EdgeS004G001082P02LogH3_exact hBridge32
theorem q11EdgeS004G001082P02LogH1_exact : hsum (q11EdgeS004G001082P02LogY ^ 2) 1 5 = q11EdgeS004G001082P02LogH1 := by
  have hBridge1 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt2 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge6 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge8 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P02LogH1 = N3.frac (421161570431821685668698501354105989054424341529446492781373107923024933391999251722316718658016161) (1257625650804047211382248095289632418003673263468255084495383358466022877969965787590552562422420355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P02LogH2 = N3.frac (82531738781239198195522704417697309571748326809024546127298632844345101408) (410381506474606963605522513646733531317131745787304552599756654058889760065) := rfl
  have hInt19 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (410381506474606963605522513646733531317131745787304552599756654058889760065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (419208550268015737127416031763210806001224421156085028165127786155340959323321929196850854140806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7887955965573742307649 : Int) * (82531738781239198195522704417697309571748326809024546127298632844345101408 : Int) * (419208550268015737127416031763210806001224421156085028165127786155340959323321929196850854140806785 : Int) = (651006721268649513760823196965061017733306791120488205415107255894658022892440841821954839069792 : Int) * 1021509360568505446279489 * 410381506474606963605522513646733531317131745787304552599756654058889760065 := rfl
  have hBridge23 : ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH2) = N3.frac (651006721268649513760823196965061017733306791120488205415107255894658022892440841821954839069792) (419208550268015737127416031763210806001224421156085028165127786155340959323321929196850854140806785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (419208550268015737127416031763210806001224421156085028165127786155340959323321929196850854140806785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1257625650804047211382248095289632418003673263468255084495383358466022877969965787590552562422420355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 419208550268015737127416031763210806001224421156085028165127786155340959323321929196850854140806785 + (651006721268649513760823196965061017733306791120488205415107255894658022892440841821954839069792 : Int) * 3) * (1257625650804047211382248095289632418003673263468255084495383358466022877969965787590552562422420355 : Int) = (421161570431821685668698501354105989054424341529446492781373107923024933391999251722316718658016161 : Int) * 3 * 419208550268015737127416031763210806001224421156085028165127786155340959323321929196850854140806785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH2)) = N3.frac (421161570431821685668698501354105989054424341529446492781373107923024933391999251722316718658016161) (1257625650804047211382248095289632418003673263468255084495383358466022877969965787590552562422420355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1257625650804047211382248095289632418003673263468255084495383358466022877969965787590552562422420355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1257625650804047211382248095289632418003673263468255084495383358466022877969965787590552562422420355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (421161570431821685668698501354105989054424341529446492781373107923024933391999251722316718658016161 : Int) * 1257625650804047211382248095289632418003673263468255084495383358466022877969965787590552562422420355 = (421161570431821685668698501354105989054424341529446492781373107923024933391999251722316718658016161 : Int) * 1257625650804047211382248095289632418003673263468255084495383358466022877969965787590552562422420355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH2)) = q11EdgeS004G001082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P02LogY ^ 2) 1 4 q11EdgeS004G001082P02LogH2 q11EdgeS004G001082P02LogH1 q11EdgeS004G001082P02LogH2_exact hBridge32
theorem q11EdgeS004G001082P02LogH0_exact : hsum (q11EdgeS004G001082P02LogY ^ 2) 0 6 = q11EdgeS004G001082P02LogH0 := by
  have hBridge1 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt2 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge6 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge8 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P02LogH0 = N3.frac (429332826103116959291450672262308709336979423936026405494798340410652808729422679365331335919565784328487107829765882838028) (428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P02LogH1 = N3.frac (421161570431821685668698501354105989054424341529446492781373107923024933391999251722316718658016161) (1257625650804047211382248095289632418003673263468255084495383358466022877969965787590552562422420355) := rfl
  have hInt19 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1257625650804047211382248095289632418003673263468255084495383358466022877969965787590552562422420355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7887955965573742307649 : Int) * (421161570431821685668698501354105989054424341529446492781373107923024933391999251722316718658016161 : Int) * (428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 : Int) = (1107367973986031234199798525633707034485801305289937214348514461462022637191925210547824950784856201380551350554825305163 : Int) * 1021509360568505446279489 * 1257625650804047211382248095289632418003673263468255084495383358466022877969965787590552562422420355 := rfl
  have hBridge23 : ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH1) = N3.frac (1107367973986031234199798525633707034485801305289937214348514461462022637191925210547824950784856201380551350554825305163) (428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 + (1107367973986031234199798525633707034485801305289937214348514461462022637191925210547824950784856201380551350554825305163 : Int) * 1) * (428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 : Int) = (429332826103116959291450672262308709336979423936026405494798340410652808729422679365331335919565784328487107829765882838028 : Int) * 1 * 428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH1)) = N3.frac (429332826103116959291450672262308709336979423936026405494798340410652808729422679365331335919565784328487107829765882838028) (428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (429332826103116959291450672262308709336979423936026405494798340410652808729422679365331335919565784328487107829765882838028 : Int) * 428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 = (429332826103116959291450672262308709336979423936026405494798340410652808729422679365331335919565784328487107829765882838028 : Int) * 428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P02LogY ^ 2) * q11EdgeS004G001082P02LogH1)) = q11EdgeS004G001082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P02LogY ^ 2) 0 5 q11EdgeS004G001082P02LogH1 q11EdgeS004G001082P02LogH0 q11EdgeS004G001082P02LogH1_exact hBridge32
theorem q11EdgeS004G001082P02LogP0_exact : (q11EdgeS004G001082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P02LogP0 := by
  have hBridge1 : q11EdgeS004G001082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082P02LogP1_exact : (q11EdgeS004G001082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P02LogP1 := by
  have hBridge1 : q11EdgeS004G001082P02LogP1 = N3.frac (7887955965573742307649) (1021509360568505446279489) := rfl
  have hBridge2 : q11EdgeS004G001082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt4 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge8 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge10 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7887955965573742307649 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1 * 1021509360568505446279489 := rfl
  have hBridge15 : (q11EdgeS004G001082P02LogP0 * (q11EdgeS004G001082P02LogY ^ 2)) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7887955965573742307649 : Int) * 1021509360568505446279489 = (7887955965573742307649 : Int) * 1021509360568505446279489 := rfl
  have hBridge19 : (q11EdgeS004G001082P02LogP0 * (q11EdgeS004G001082P02LogY ^ 2)) = q11EdgeS004G001082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P02LogY ^ 2) 0 q11EdgeS004G001082P02LogP0 q11EdgeS004G001082P02LogP1 q11EdgeS004G001082P02LogP0_exact hBridge19
theorem q11EdgeS004G001082P02LogP2_exact : (q11EdgeS004G001082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P02LogP2 := by
  have hBridge1 : q11EdgeS004G001082P02LogP2 = N3.frac (62219849314830389341314769588156399763907201) (1043481373729076869494148821483520953272302101121) := rfl
  have hBridge2 : q11EdgeS004G001082P02LogP1 = N3.frac (7887955965573742307649) (1021509360568505446279489) := rfl
  have hBridge3 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt4 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge8 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge10 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge9.trans hBridge8
  have hInt11 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1043481373729076869494148821483520953272302101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7887955965573742307649 : Int) * (7887955965573742307649 : Int) * (1043481373729076869494148821483520953272302101121 : Int) = (62219849314830389341314769588156399763907201 : Int) * 1021509360568505446279489 * 1021509360568505446279489 := rfl
  have hBridge15 : (q11EdgeS004G001082P02LogP1 * (q11EdgeS004G001082P02LogY ^ 2)) = N3.frac (62219849314830389341314769588156399763907201) (1043481373729076869494148821483520953272302101121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1043481373729076869494148821483520953272302101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1043481373729076869494148821483520953272302101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62219849314830389341314769588156399763907201 : Int) * 1043481373729076869494148821483520953272302101121 = (62219849314830389341314769588156399763907201 : Int) * 1043481373729076869494148821483520953272302101121 := rfl
  have hBridge19 : (q11EdgeS004G001082P02LogP1 * (q11EdgeS004G001082P02LogY ^ 2)) = q11EdgeS004G001082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P02LogY ^ 2) 1 q11EdgeS004G001082P02LogP1 q11EdgeS004G001082P02LogP2 q11EdgeS004G001082P02LogP1_exact hBridge19
theorem q11EdgeS004G001082P02LogP3_exact : (q11EdgeS004G001082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P02LogP3 := by
  have hBridge1 : q11EdgeS004G001082P02LogP3 = N3.frac (490787431580015692495560096815217935869831975974475841282428480449) (1065925990843134970403954580900606574849692846200791045713653646906207169) := rfl
  have hBridge2 : q11EdgeS004G001082P02LogP2 = N3.frac (62219849314830389341314769588156399763907201) (1043481373729076869494148821483520953272302101121) := rfl
  have hBridge3 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt4 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge8 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge10 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge9.trans hBridge8
  have hInt11 : (1043481373729076869494148821483520953272302101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1065925990843134970403954580900606574849692846200791045713653646906207169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62219849314830389341314769588156399763907201 : Int) * (7887955965573742307649 : Int) * (1065925990843134970403954580900606574849692846200791045713653646906207169 : Int) = (490787431580015692495560096815217935869831975974475841282428480449 : Int) * 1043481373729076869494148821483520953272302101121 * 1021509360568505446279489 := rfl
  have hBridge15 : (q11EdgeS004G001082P02LogP2 * (q11EdgeS004G001082P02LogY ^ 2)) = N3.frac (490787431580015692495560096815217935869831975974475841282428480449) (1065925990843134970403954580900606574849692846200791045713653646906207169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1065925990843134970403954580900606574849692846200791045713653646906207169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1065925990843134970403954580900606574849692846200791045713653646906207169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (490787431580015692495560096815217935869831975974475841282428480449 : Int) * 1065925990843134970403954580900606574849692846200791045713653646906207169 = (490787431580015692495560096815217935869831975974475841282428480449 : Int) * 1065925990843134970403954580900606574849692846200791045713653646906207169 := rfl
  have hBridge19 : (q11EdgeS004G001082P02LogP2 * (q11EdgeS004G001082P02LogY ^ 2)) = q11EdgeS004G001082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P02LogY ^ 2) 2 q11EdgeS004G001082P02LogP2 q11EdgeS004G001082P02LogP3 q11EdgeS004G001082P02LogP2_exact hBridge19
theorem q11EdgeS004G001082P02LogP4_exact : (q11EdgeS004G001082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P02LogP4 := by
  have hBridge1 : q11EdgeS004G001082P02LogP4 = N3.frac (3871309648760199669973802903293611241652953592502415289969610276744156604212609739654401) (1088853377319521395136145537047300794808375119885935138091241003000885608632005010900911309456641) := rfl
  have hBridge2 : q11EdgeS004G001082P02LogP3 = N3.frac (490787431580015692495560096815217935869831975974475841282428480449) (1065925990843134970403954580900606574849692846200791045713653646906207169) := rfl
  have hBridge3 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt4 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge8 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge10 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge9.trans hBridge8
  have hInt11 : (1065925990843134970403954580900606574849692846200791045713653646906207169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1088853377319521395136145537047300794808375119885935138091241003000885608632005010900911309456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (490787431580015692495560096815217935869831975974475841282428480449 : Int) * (7887955965573742307649 : Int) * (1088853377319521395136145537047300794808375119885935138091241003000885608632005010900911309456641 : Int) = (3871309648760199669973802903293611241652953592502415289969610276744156604212609739654401 : Int) * 1065925990843134970403954580900606574849692846200791045713653646906207169 * 1021509360568505446279489 := rfl
  have hBridge15 : (q11EdgeS004G001082P02LogP3 * (q11EdgeS004G001082P02LogY ^ 2)) = N3.frac (3871309648760199669973802903293611241652953592502415289969610276744156604212609739654401) (1088853377319521395136145537047300794808375119885935138091241003000885608632005010900911309456641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1088853377319521395136145537047300794808375119885935138091241003000885608632005010900911309456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1088853377319521395136145537047300794808375119885935138091241003000885608632005010900911309456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3871309648760199669973802903293611241652953592502415289969610276744156604212609739654401 : Int) * 1088853377319521395136145537047300794808375119885935138091241003000885608632005010900911309456641 = (3871309648760199669973802903293611241652953592502415289969610276744156604212609739654401 : Int) * 1088853377319521395136145537047300794808375119885935138091241003000885608632005010900911309456641 := rfl
  have hBridge19 : (q11EdgeS004G001082P02LogP3 * (q11EdgeS004G001082P02LogY ^ 2)) = q11EdgeS004G001082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P02LogY ^ 2) 3 q11EdgeS004G001082P02LogP3 q11EdgeS004G001082P02LogP4 q11EdgeS004G001082P02LogP3_exact hBridge19
theorem q11EdgeS004G001082P02LogP5_exact : (q11EdgeS004G001082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P02LogP5 := by
  have hBridge1 : q11EdgeS004G001082P02LogP5 = N3.frac (30536720038521205972864406615245936833099444246232259746782032584242676548353377052601215673105934133478813249) (1112273917218521891057794477238116889097386032807107709819350197270625418421378582220216911607223189940536510335613136449) := rfl
  have hBridge2 : q11EdgeS004G001082P02LogP4 = N3.frac (3871309648760199669973802903293611241652953592502415289969610276744156604212609739654401) (1088853377319521395136145537047300794808375119885935138091241003000885608632005010900911309456641) := rfl
  have hBridge3 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt4 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge8 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge10 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge9.trans hBridge8
  have hInt11 : (1088853377319521395136145537047300794808375119885935138091241003000885608632005010900911309456641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1112273917218521891057794477238116889097386032807107709819350197270625418421378582220216911607223189940536510335613136449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3871309648760199669973802903293611241652953592502415289969610276744156604212609739654401 : Int) * (7887955965573742307649 : Int) * (1112273917218521891057794477238116889097386032807107709819350197270625418421378582220216911607223189940536510335613136449 : Int) = (30536720038521205972864406615245936833099444246232259746782032584242676548353377052601215673105934133478813249 : Int) * 1088853377319521395136145537047300794808375119885935138091241003000885608632005010900911309456641 * 1021509360568505446279489 := rfl
  have hBridge15 : (q11EdgeS004G001082P02LogP4 * (q11EdgeS004G001082P02LogY ^ 2)) = N3.frac (30536720038521205972864406615245936833099444246232259746782032584242676548353377052601215673105934133478813249) (1112273917218521891057794477238116889097386032807107709819350197270625418421378582220216911607223189940536510335613136449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1112273917218521891057794477238116889097386032807107709819350197270625418421378582220216911607223189940536510335613136449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1112273917218521891057794477238116889097386032807107709819350197270625418421378582220216911607223189940536510335613136449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30536720038521205972864406615245936833099444246232259746782032584242676548353377052601215673105934133478813249 : Int) * 1112273917218521891057794477238116889097386032807107709819350197270625418421378582220216911607223189940536510335613136449 = (30536720038521205972864406615245936833099444246232259746782032584242676548353377052601215673105934133478813249 : Int) * 1112273917218521891057794477238116889097386032807107709819350197270625418421378582220216911607223189940536510335613136449 := rfl
  have hBridge19 : (q11EdgeS004G001082P02LogP4 * (q11EdgeS004G001082P02LogY ^ 2)) = q11EdgeS004G001082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P02LogY ^ 2) 4 q11EdgeS004G001082P02LogP4 q11EdgeS004G001082P02LogP5 q11EdgeS004G001082P02LogP4_exact hBridge19
theorem q11EdgeS004G001082P02LogP6_exact : (q11EdgeS004G001082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P02LogP6 := by
  have hBridge1 : q11EdgeS004G001082P02LogP6 = N3.frac (240872302996908584655582041185208314110666235744546044151991435558448081263843735687840438616209066763501856645548511786731175241601) (1136198217954919056773788551441105676855506194930973635340744861093904308010579899325033430826195896249469089556444184642532627197587781146994561) := rfl
  have hBridge2 : q11EdgeS004G001082P02LogP5 = N3.frac (30536720038521205972864406615245936833099444246232259746782032584242676548353377052601215673105934133478813249) (1112273917218521891057794477238116889097386032807107709819350197270625418421378582220216911607223189940536510335613136449) := rfl
  have hBridge3 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hInt4 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge8 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge10 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge9.trans hBridge8
  have hInt11 : (1112273917218521891057794477238116889097386032807107709819350197270625418421378582220216911607223189940536510335613136449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1136198217954919056773788551441105676855506194930973635340744861093904308010579899325033430826195896249469089556444184642532627197587781146994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30536720038521205972864406615245936833099444246232259746782032584242676548353377052601215673105934133478813249 : Int) * (7887955965573742307649 : Int) * (1136198217954919056773788551441105676855506194930973635340744861093904308010579899325033430826195896249469089556444184642532627197587781146994561 : Int) = (240872302996908584655582041185208314110666235744546044151991435558448081263843735687840438616209066763501856645548511786731175241601 : Int) * 1112273917218521891057794477238116889097386032807107709819350197270625418421378582220216911607223189940536510335613136449 * 1021509360568505446279489 := rfl
  have hBridge15 : (q11EdgeS004G001082P02LogP5 * (q11EdgeS004G001082P02LogY ^ 2)) = N3.frac (240872302996908584655582041185208314110666235744546044151991435558448081263843735687840438616209066763501856645548511786731175241601) (1136198217954919056773788551441105676855506194930973635340744861093904308010579899325033430826195896249469089556444184642532627197587781146994561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1136198217954919056773788551441105676855506194930973635340744861093904308010579899325033430826195896249469089556444184642532627197587781146994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1136198217954919056773788551441105676855506194930973635340744861093904308010579899325033430826195896249469089556444184642532627197587781146994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240872302996908584655582041185208314110666235744546044151991435558448081263843735687840438616209066763501856645548511786731175241601 : Int) * 1136198217954919056773788551441105676855506194930973635340744861093904308010579899325033430826195896249469089556444184642532627197587781146994561 = (240872302996908584655582041185208314110666235744546044151991435558448081263843735687840438616209066763501856645548511786731175241601 : Int) * 1136198217954919056773788551441105676855506194930973635340744861093904308010579899325033430826195896249469089556444184642532627197587781146994561 := rfl
  have hBridge19 : (q11EdgeS004G001082P02LogP5 * (q11EdgeS004G001082P02LogY ^ 2)) = q11EdgeS004G001082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P02LogY ^ 2) 5 q11EdgeS004G001082P02LogP5 q11EdgeS004G001082P02LogP6 q11EdgeS004G001082P02LogP5_exact hBridge19
def q11EdgeS004G001082P02LogPositive : QI := ⟨((665254900897 : Rat) / 549755813888), ((1330509801797 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G001082P02LogPositive_exact : logPos q11EdgeS004G001082P02LogArgument q11EdgeS004G001082P02LogK = q11EdgeS004G001082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082P02LogArgument q11EdgeS004G001082P02LogK q11EdgeS004G001082P02LogDown q11EdgeS004G001082P02LogUp q11EdgeS004G001082P02LogY q11EdgeS004G001082P02LogH0 q11EdgeS004G001082P02LogP6 q11EdgeS004G001082P02LogPositive
    q11EdgeS004G001082P02LogDown_exact q11EdgeS004G001082P02LogUp_exact q11EdgeS004G001082P02LogY_exact q11EdgeS004G001082P02LogH0_exact q11EdgeS004G001082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P02LogDown = N3.frac (460941648545) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G001082P02LogUp = N3.frac (921883297091) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082P02LogY = N3.frac (-88814165343) (1010697462433) := rfl
  have hBridge7 : q11EdgeS004G001082P02LogH0 = N3.frac (429332826103116959291450672262308709336979423936026405494798340410652808729422679365331335919565784328487107829765882838028) (428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865) := rfl
  have hBridge8 : q11EdgeS004G001082P02LogP6 = N3.frac (240872302996908584655582041185208314110666235744546044151991435558448081263843735687840438616209066763501856645548511786731175241601) (1136198217954919056773788551441105676855506194930973635340744861093904308010579899325033430826195896249469089556444184642532627197587781146994561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (460941648545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460941648544 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1010697462433 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010697462432 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-88814165343 : Int) * 1 < (0 : Int) * 1010697462433 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88814165342 rfl
  have hBridge16 : q11EdgeS004G001082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G001082P02LogY) = N3.frac (88814165343) (1010697462433) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-88814165343) (1010697462433))
  have hInt18 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-88814165343 : Int) * (429332826103116959291450672262308709336979423936026405494798340410652808729422679365331335919565784328487107829765882838028 : Int) * (432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545 : Int) = (-38130836604699695990178300132633189577963418461643141032028983531673717073062299594086611570339390518115732219836697015356984880063604 : Int) * 1010697462433 * 428225458129130928057250873736675002302493622630736468280449825949190786092230754154783510968780928127106556479211057532865 := rfl
  have hBridge22 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogH0) = N3.frac (-38130836604699695990178300132633189577963418461643141032028983531673717073062299594086611570339390518115732219836697015356984880063604) (432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38130836604699695990178300132633189577963418461643141032028983531673717073062299594086611570339390518115732219836697015356984880063604 : Int) * (432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545 : Int) = (-76261673209399391980356600265266379155926836923286282064057967063347434146124599188173223140678781036231464439673394030713969760127208 : Int) * 1 * 432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogH0)) = N3.frac (-76261673209399391980356600265266379155926836923286282064057967063347434146124599188173223140678781036231464439673394030713969760127208) (432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1136198217954919056773788551441105676855506194930973635340744861093904308010579899325033430826195896249469089556444184642532627197587781146994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1148352655707933349471181948649232392845651010020446500832915920399694152630819938764607898008928231001896550738168958940807435511010770504034360967152826913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88814165343 : Int) * (240872302996908584655582041185208314110666235744546044151991435558448081263843735687840438616209066763501856645548511786731175241601 : Int) * (1148352655707933349471181948649232392845651010020446500832915920399694152630819938764607898008928231001896550738168958940807435511010770504034360967152826913 : Int) = (21392872544916633455456976113724526895322991061303529075791545580407937429848117949094650549861634175389379773805228870754326951400259186034143 : Int) * 1010697462433 * 1136198217954919056773788551441105676855506194930973635340744861093904308010579899325033430826195896249469089556444184642532627197587781146994561 := rfl
  have hBridge32 : ((-q11EdgeS004G001082P02LogY) * q11EdgeS004G001082P02LogP6) = N3.frac (21392872544916633455456976113724526895322991061303529075791545580407937429848117949094650549861634175389379773805228870754326951400259186034143) (1148352655707933349471181948649232392845651010020446500832915920399694152630819938764607898008928231001896550738168958940807435511010770504034360967152826913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1010697462433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-88814165343 : Int) * (-88814165343 : Int) * (1021509360568505446279489 : Int) = (7887955965573742307649 : Int) * 1010697462433 * 1010697462433 := rfl
  have hBridge37 : (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) = N3.frac (7887955965573742307649) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G001082P02LogY ^ 2) = (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogY) := pow_two q11EdgeS004G001082P02LogY
  have hBridge39 : (q11EdgeS004G001082P02LogY ^ 2) = N3.frac (7887955965573742307649) (1021509360568505446279489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1021509360568505446279489 - (7887955965573742307649 : Int) * 1) * (1021509360568505446279489 : Int) = (1013621404602931703971840 : Int) * 1 * 1021509360568505446279489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G001082P02LogY ^ 2)) = N3.frac (1013621404602931703971840) (1021509360568505446279489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1148352655707933349471181948649232392845651010020446500832915920399694152630819938764607898008928231001896550738168958940807435511010770504034360967152826913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1021509360568505446279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1139485233116590021372040590838892140080129946506105986972353725010712255805674211535239363568165214459023874645369679167913588252014714150576953629113057280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1013621404602931703971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (21392872544916633455456976113724526895322991061303529075791545580407937429848117949094650549861634175389379773805228870754326951400259186034143 : Int) * 1021509360568505446279489 * (1139485233116590021372040590838892140080129946506105986972353725010712255805674211535239363568165214459023874645369679167913588252014714150576953629113057280 : Int) = (21392872544916633455456976113724526895322991061303529075791545580407937429848117949094650549861634175389379773805228870754326951400259186034143 : Int) * 1148352655707933349471181948649232392845651010020446500832915920399694152630819938764607898008928231001896550738168958940807435511010770504034360967152826913 * (1013621404602931703971840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G001082P02LogY) * q11EdgeS004G001082P02LogP6) / ((1 : Rat) - (q11EdgeS004G001082P02LogY ^ 2))) = N3.frac (21392872544916633455456976113724526895322991061303529075791545580407937429848117949094650549861634175389379773805228870754326951400259186034143) (1139485233116590021372040590838892140080129946506105986972353725010712255805674211535239363568165214459023874645369679167913588252014714150576953629113057280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1139485233116590021372040590838892140080129946506105986972353725010712255805674211535239363568165214459023874645369679167913588252014714150576953629113057280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (569742616558295010686020295419446070040064973253052993486176862505356127902837105767619681784082607229511937322684839583956794126007357075288476814556528640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (21392872544916633455456976113724526895322991061303529075791545580407937429848117949094650549861634175389379773805228870754326951400259186034143 : Int) * (569742616558295010686020295419446070040064973253052993486176862505356127902837105767619681784082607229511937322684839583956794126007357075288476814556528640 : Int) = (21392872544916633455456976113724526895322991061303529075791545580407937429848117949094650549861634175389379773805228870754326951400259186034143 : Int) * 1 * 1139485233116590021372040590838892140080129946506105986972353725010712255805674211535239363568165214459023874645369679167913588252014714150576953629113057280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G001082P02LogY) * q11EdgeS004G001082P02LogP6) / ((1 : Rat) - (q11EdgeS004G001082P02LogY ^ 2)))) = N3.frac (21392872544916633455456976113724526895322991061303529075791545580407937429848117949094650549861634175389379773805228870754326951400259186034143) (569742616558295010686020295419446070040064973253052993486176862505356127902837105767619681784082607229511937322684839583956794126007357075288476814556528640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G001082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G001082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G001082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G001082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((921883297091 : Int) * 549755813888 - (460941648545 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G001082P02LogUp - q11EdgeS004G001082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (921883297090 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (460941648545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (921883297090 : Int) = (1 : Int) * 1099511627776 * (460941648545 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G001082P02LogUp - q11EdgeS004G001082P02LogDown) / q11EdgeS004G001082P02LogDown) = N3.frac (1) (921883297090) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (569742616558295010686020295419446070040064973253052993486176862505356127902837105767619681784082607229511937322684839583956794126007357075288476814556528640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6267168782141245117546223249613906770440714705783582928347945487558917406931208163443816499624908679524631310549533235423524735386080927828173244960121815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76261673209399391980356600265266379155926836923286282064057967063347434146124599188173223140678781036231464439673394030713969760127208 : Int) * 569742616558295010686020295419446070040064973253052993486176862505356127902837105767619681784082607229511937322684839583956794126007357075288476814556528640 - (21392872544916633455456976113724526895322991061303529075791545580407937429848117949094650549861634175389379773805228870754326951400259186034143 : Int) * 432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545) * (6267168782141245117546223249613906770440714705783582928347945487558917406931208163443816499624908679524631310549533235423524735386080927828173244960121815040 : Int) = (-1104292347369966439766025412785863345615021876915614692446912483235310116606362050873160164645262111287423378797275384290439282924068056735509622676149944469 : Int) * 432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545 * 569742616558295010686020295419446070040064973253052993486176862505356127902837105767619681784082607229511937322684839583956794126007357075288476814556528640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P02LogY) * q11EdgeS004G001082P02LogP6) / ((1 : Rat) - (q11EdgeS004G001082P02LogY ^ 2))))) = N3.frac (-1104292347369966439766025412785863345615021876915614692446912483235310116606362050873160164645262111287423378797275384290439282924068056735509622676149944469) (6267168782141245117546223249613906770440714705783582928347945487558917406931208163443816499624908679524631310549533235423524735386080927828173244960121815040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G001082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6267168782141245117546223249613906770440714705783582928347945487558917406931208163443816499624908679524631310549533235423524735386080927828173244960121815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (597683790411114227060911488496199299854346724108084004244608448749438992207642380089170122110834949448073512129739116232254479921920864851777386184704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1104292347369966439766025412785863345615021876915614692446912483235310116606362050873160164645262111287423378797275384290439282924068056735509622676149944469 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6267168782141245117546223249613906770440714705783582928347945487558917406931208163443816499624908679524631310549533235423524735386080927828173244960121815040) * (597683790411114227060911488496199299854346724108084004244608448749438992207642380089170122110834949448073512129739116232254479921920864851777386184704000000000000000000000 : Int) = (723252143430619613250267604802979356233824933891530997513136805368462162557892856309723485630613249111967010315945452110934684437794655037811113747640912966925417470662011 : Int) * 6267168782141245117546223249613906770440714705783582928347945487558917406931208163443816499624908679524631310549533235423524735386080927828173244960121815040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P02LogY) * q11EdgeS004G001082P02LogP6) / ((1 : Rat) - (q11EdgeS004G001082P02LogY ^ 2))))) + ((q11EdgeS004G001082P02LogK : Rat) * L2.lo)) = N3.frac (723252143430619613250267604802979356233824933891530997513136805368462162557892856309723485630613249111967010315945452110934684437794655037811113747640912966925417470662011) (597683790411114227060911488496199299854346724108084004244608448749438992207642380089170122110834949448073512129739116232254479921920864851777386184704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (569742616558295010686020295419446070040064973253052993486176862505356127902837105767619681784082607229511937322684839583956794126007357075288476814556528640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (895309826020177873935174749944843824348673529397654704049706498222702486704458309063402357089272668503518758649933319346217819340868703975453320708588830720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76261673209399391980356600265266379155926836923286282064057967063347434146124599188173223140678781036231464439673394030713969760127208 : Int) * 569742616558295010686020295419446070040064973253052993486176862505356127902837105767619681784082607229511937322684839583956794126007357075288476814556528640 + (21392872544916633455456976113724526895322991061303529075791545580407937429848117949094650549861634175389379773805228870754326951400259186034143 : Int) * 432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545) * (895309826020177873935174749944843824348673529397654704049706498222702486704458309063402357089272668503518758649933319346217819340868703975453320708588830720 : Int) = (-157756049624213685224291035264263327448645705331988226663366257942234671800513296607100500864340289853618060406488116847916509698415923077511259567722456189 : Int) * 432806383880321520623081740631729509473954736661050850281003034070623643093202131520521566244617305541553151916135410566301025000360545 * 569742616558295010686020295419446070040064973253052993486176862505356127902837105767619681784082607229511937322684839583956794126007357075288476814556528640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P02LogY) * q11EdgeS004G001082P02LogP6) / ((1 : Rat) - (q11EdgeS004G001082P02LogY ^ 2))))) = N3.frac (-157756049624213685224291035264263327448645705331988226663366257942234671800513296607100500864340289853618060406488116847916509698415923077511259567722456189) (895309826020177873935174749944843824348673529397654704049706498222702486704458309063402357089272668503518758649933319346217819340868703975453320708588830720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (895309826020177873935174749944843824348673529397654704049706498222702486704458309063402357089272668503518758649933319346217819340868703975453320708588830720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (921883297090 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6267168782141245117546223249613906770440714705783582928347945487558917406931208163443816499624908679524631310549533235423524735386080927828173244960121815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-157756049624213685224291035264263327448645705331988226663366257942234671800513296607100500864340289853618060406488116847916509698415923077511259567722456189 : Int) * 921883297090 + (1 : Int) * 895309826020177873935174749944843824348673529397654704049706498222702486704458309063402357089272668503518758649933319346217819340868703975453320708588830720) * (6267168782141245117546223249613906770440714705783582928347945487558917406931208163443816499624908679524631310549533235423524735386080927828173244960121815040 : Int) = (-1104292347362697572975007294816778604163384275159405558272387556401768780989293273547405249831691721757467391573785785774407947050183065685873621348059529067 : Int) * 895309826020177873935174749944843824348673529397654704049706498222702486704458309063402357089272668503518758649933319346217819340868703975453320708588830720 * 921883297090 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P02LogY) * q11EdgeS004G001082P02LogP6) / ((1 : Rat) - (q11EdgeS004G001082P02LogY ^ 2))))) + ((q11EdgeS004G001082P02LogUp - q11EdgeS004G001082P02LogDown) / q11EdgeS004G001082P02LogDown)) = N3.frac (-1104292347362697572975007294816778604163384275159405558272387556401768780989293273547405249831691721757467391573785785774407947050183065685873621348059529067) (6267168782141245117546223249613906770440714705783582928347945487558917406931208163443816499624908679524631310549533235423524735386080927828173244960121815040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G001082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6267168782141245117546223249613906770440714705783582928347945487558917406931208163443816499624908679524631310549533235423524735386080927828173244960121815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (597683790411114227060911488496199299854346724108084004244608448749438992207642380089170122110834949448073512129739116232254479921920864851777386184704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1104292347362697572975007294816778604163384275159405558272387556401768780989293273547405249831691721757467391573785785774407947050183065685873621348059529067 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6267168782141245117546223249613906770440714705783582928347945487558917406931208163443816499624908679524631310549533235423524735386080927828173244960121815040) * (597683790411114227060911488496199299854346724108084004244608448749438992207642380089170122110834949448073512129739116232254479921920864851777386184704000000000000000000000 : Int) = (723252143431312826408260201956964115725433558183469488162875723314811163629228140380775345450734328161730081397368202190574176329177259400344974030430389100048466871937669 : Int) * 6267168782141245117546223249613906770440714705783582928347945487558917406931208163443816499624908679524631310549533235423524735386080927828173244960121815040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P02LogY) * q11EdgeS004G001082P02LogP6) / ((1 : Rat) - (q11EdgeS004G001082P02LogY ^ 2))))) + ((q11EdgeS004G001082P02LogUp - q11EdgeS004G001082P02LogDown) / q11EdgeS004G001082P02LogDown)) + ((q11EdgeS004G001082P02LogK : Rat) * L2.hi)) = N3.frac (723252143431312826408260201956964115725433558183469488162875723314811163629228140380775345450734328161730081397368202190574176329177259400344974030430389100048466871937669) (597683790411114227060911488496199299854346724108084004244608448749438992207642380089170122110834949448073512129739116232254479921920864851777386184704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (597683790411114227060911488496199299854346724108084004244608448749438992207642380089170122110834949448073512129739116232254479921920864851777386184704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1330509801794 : Int) * 597683790411114227060911488496199299854346724108084004244608448749438992207642380089170122110834949448073512129739116232254479921920864851777386184704000000000000000000000 ≤ (723252143430619613250267604802979356233824933891530997513136805368462162557892856309723485630613249111967010315945452110934684437794655037811113747640912966925417470662011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503367863566456500468866175648992971292787375834214975700447117008520653229990886538333898206735674816721747812414064333014086564705223470238981639935413155936438935617536 rfl
  have hInt115 : (723252143430619613250267604802979356233824933891530997513136805368462162557892856309723485630613249111967010315945452110934684437794655037811113747640912966925417470662011 : Int) * 1099511627776 < ((1330509801794 : Int)+1) * 597683790411114227060911488496199299854346724108084004244608448749438992207642380089170122110834949448073512129739116232254479921920864851777386184704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94315926844657726592045312847206328561559348273869028544161331740918338977651493550836223904099274631351764317325051899240393357215641381538404544768586844063561064382463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P02LogY) * q11EdgeS004G001082P02LogP6) / ((1 : Rat) - (q11EdgeS004G001082P02LogY ^ 2))))) + ((q11EdgeS004G001082P02LogK : Rat) * L2.lo))) = N3.frac (1330509801794) 1099511627776 := root129_rdn_cert (1330509801794 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (597683790411114227060911488496199299854346724108084004244608448749438992207642380089170122110834949448073512129739116232254479921920864851777386184704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1330509801797 : Int)-1) * 597683790411114227060911488496199299854346724108084004244608448749438992207642380089170122110834949448073512129739116232254479921920864851777386184704000000000000000000000 < (723252143431312826408260201956964115725433558183469488162875723314811163629228140380775345450734328161730081397368202190574176329177259400344974030430389100048466871937669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70196210484410007682651031971059079533399216381040507818319423645068751640300557693491837399631367788495297615787196616145436580667041213496790322953530857397377401094143 rfl
  have hInt119 : (723252143431312826408260201956964115725433558183469488162875723314811163629228140380775345450734328161730081397368202190574176329177259400344974030430389100048466871937669 : Int) * 1099511627776 ≤ (1330509801797 : Int) * 597683790411114227060911488496199299854346724108084004244608448749438992207642380089170122110834949448073512129739116232254479921920864851777386184704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 527487579926704219378260456525140220320947507727043496426289025104370240567341822395678284711203581659578214513951919616109043341253823638280595861750469142602622598905856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P02LogY) * q11EdgeS004G001082P02LogP6) / ((1 : Rat) - (q11EdgeS004G001082P02LogY ^ 2))))) + ((q11EdgeS004G001082P02LogUp - q11EdgeS004G001082P02LogDown) / q11EdgeS004G001082P02LogDown)) + ((q11EdgeS004G001082P02LogK : Rat) * L2.hi))) = N3.frac (1330509801797) 1099511627776 := root129_rup_cert (1330509801797 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G001082P02LogPositive.lo = N3.frac (665254900897) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G001082P02LogPositive.hi = N3.frac (1330509801797) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1330509801794 : Int) * 549755813888 = (665254900897 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P02LogY) * q11EdgeS004G001082P02LogP6) / ((1 : Rat) - (q11EdgeS004G001082P02LogY ^ 2))))) + ((q11EdgeS004G001082P02LogK : Rat) * L2.lo))) = q11EdgeS004G001082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1330509801797 : Int) * 1099511627776 = (1330509801797 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G001082P02LogY * q11EdgeS004G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P02LogY) * q11EdgeS004G001082P02LogP6) / ((1 : Rat) - (q11EdgeS004G001082P02LogY ^ 2))))) + ((q11EdgeS004G001082P02LogUp - q11EdgeS004G001082P02LogDown) / q11EdgeS004G001082P02LogDown)) + ((q11EdgeS004G001082P02LogK : Rat) * L2.hi))) = q11EdgeS004G001082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G001082P02LogValue : QI := ⟨((665254900897 : Rat) / 549755813888), ((1330509801797 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G001082P02LogValue_exact : logI q11EdgeS004G001082P02LogArgument = q11EdgeS004G001082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082P02LogArgument q11EdgeS004G001082P02LogK q11EdgeS004G001082P02LogPositive q11EdgeS004G001082P02LogValue q11EdgeS004G001082P02LogK_exact q11EdgeS004G001082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P02LogArgument = N3.frac (95590891525247077209332865588424604131732441) (28502332419199200701929519139095086025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt7 : (0 : Int) * 28502332419199200701929519139095086025000000 < (95590891525247077209332865588424604131732441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95590891525247077209332865588424604131732440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P02LogPositive.lo = N3.frac (665254900897) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G001082P02LogPositive.hi = N3.frac (1330509801797) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G001082P02LogValue.lo = N3.frac (665254900897) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G001082P02LogValue.hi = N3.frac (1330509801797) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (665254900897 : Int) * 549755813888 = (665254900897 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G001082P02LogPositive.lo = q11EdgeS004G001082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1330509801797 : Int) * 1099511627776 = (1330509801797 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G001082P02LogPositive.hi = q11EdgeS004G001082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082P02AtanMagnitude : Rat := ((9311739826282974960229 : Rat) / 2980334365950000000000)
def q11EdgeS004G001082P02AtanReduced : Rat := ((2980334365950000000000 : Rat) / 9311739826282974960229)
def q11EdgeS004G001082P02AtanRatio : Rat := ((2609597637517025039771 : Rat) / 40227293671081899840916)
def q11EdgeS004G001082P02AtanDown : Rat := ((8915846321 : Rat) / 137438953472)
def q11EdgeS004G001082P02AtanUp : Rat := ((71326770569 : Rat) / 1099511627776)
def q11EdgeS004G001082P02AtanIndex : Nat := 1
theorem q11EdgeS004G001082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082P02AtanArgument = q11EdgeS004G001082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082P02AtanArgument = N3.frac (9311739826282974960229) (2980334365950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (0 : Int) * 2980334365950000000000 ≤ (9311739826282974960229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9311739826282974960229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082P02AtanMagnitude = N3.frac (9311739826282974960229) (2980334365950000000000) := rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9311739826282974960229 : Int) * 2980334365950000000000 = (9311739826282974960229 : Int) * 2980334365950000000000 := rfl
  have hBridge11 : q11EdgeS004G001082P02AtanArgument = q11EdgeS004G001082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082P02AtanMagnitude = q11EdgeS004G001082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G001082P02AtanMagnitude = N3.frac (9311739826282974960229) (2980334365950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (1 : Int) * 2980334365950000000000 < (9311739826282974960229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6331405460332974960228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9311739826282974960229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9311739826282974960229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2980334365950000000000 * (9311739826282974960229 : Int) = (2980334365950000000000 : Int) * 1 * (9311739826282974960229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082P02AtanMagnitude) = N3.frac (2980334365950000000000) (9311739826282974960229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082P02AtanReduced = N3.frac (2980334365950000000000) (9311739826282974960229) := rfl
  have hInt14 : (9311739826282974960229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9311739826282974960229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2980334365950000000000 : Int) * 9311739826282974960229 = (2980334365950000000000 : Int) * 9311739826282974960229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082P02AtanMagnitude) = q11EdgeS004G001082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082P02AtanIndex_exact : atIdx q11EdgeS004G001082P02AtanReduced = q11EdgeS004G001082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G001082P02AtanReduced = N3.frac (2980334365950000000000) (9311739826282974960229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9311739826282974960229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9311739826282974960228 rfl
  have hInt12 : (1 : Int) * 9311739826282974960229 ≤ (2980334365950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14530935101317025039771 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9311739826282974960229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9311739826282974960228 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2980334365950000000000 : Int) * 8 < (3 : Int) * 9311739826282974960229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4092544551248924880686 rfl
  have hBridge25 : q11EdgeS004G001082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G001082P02AtanIndex]
theorem q11EdgeS004G001082P02AtanRatio_exact : (q11EdgeS004G001082P02AtanReduced - (q11EdgeS004G001082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082P02AtanReduced * ((q11EdgeS004G001082P02AtanIndex : Rat) / 4)) = q11EdgeS004G001082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G001082P02AtanReduced = N3.frac (2980334365950000000000) (9311739826282974960229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G001082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G001082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G001082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9311739826282974960229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37246959305131899840916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2980334365950000000000 : Int) * 4 - (1 : Int) * 9311739826282974960229) * (37246959305131899840916 : Int) = (2609597637517025039771 : Int) * 9311739826282974960229 * 4 := rfl
  have hBridge16 : (q11EdgeS004G001082P02AtanReduced - ((q11EdgeS004G001082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2609597637517025039771) (37246959305131899840916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9311739826282974960229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9311739826282974960229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2980334365950000000000 : Int) * (1 : Int) * (9311739826282974960229 : Int) = (745083591487500000000 : Int) * 9311739826282974960229 * 4 := rfl
  have hBridge22 : (q11EdgeS004G001082P02AtanReduced * ((q11EdgeS004G001082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (745083591487500000000) (9311739826282974960229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9311739826282974960229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9311739826282974960229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9311739826282974960229 + (745083591487500000000 : Int) * 1) * (9311739826282974960229 : Int) = (10056823417770474960229 : Int) * 1 * 9311739826282974960229 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082P02AtanReduced * ((q11EdgeS004G001082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10056823417770474960229) (9311739826282974960229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37246959305131899840916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9311739826282974960229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40227293671081899840916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10056823417770474960229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2609597637517025039771 : Int) * 9311739826282974960229 * (40227293671081899840916 : Int) = (2609597637517025039771 : Int) * 37246959305131899840916 * (10056823417770474960229 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P02AtanReduced - ((q11EdgeS004G001082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P02AtanReduced * ((q11EdgeS004G001082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2609597637517025039771) (40227293671081899840916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082P02AtanRatio = N3.frac (2609597637517025039771) (40227293671081899840916) := rfl
  have hInt35 : (40227293671081899840916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (40227293671081899840916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2609597637517025039771 : Int) * 40227293671081899840916 = (2609597637517025039771 : Int) * 40227293671081899840916 := rfl
  have hBridge38 : ((q11EdgeS004G001082P02AtanReduced - ((q11EdgeS004G001082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P02AtanReduced * ((q11EdgeS004G001082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082P02AtanDown_exact : rdn q11EdgeS004G001082P02AtanRatio = q11EdgeS004G001082P02AtanDown := by
  have hBridge1 : q11EdgeS004G001082P02AtanRatio = N3.frac (2609597637517025039771) (40227293671081899840916) := rfl
  have hInt2 : 0 < (40227293671081899840916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71326770568 : Int) * 40227293671081899840916 ≤ (2609597637517025039771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17931082100992117319008 rfl
  have hInt4 : (2609597637517025039771 : Int) * 1099511627776 < ((71326770568 : Int)+1) * 40227293671081899840916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22296211570089782521907 rfl
  have hBridge5 : (rdn q11EdgeS004G001082P02AtanRatio) = N3.frac (71326770568) 1099511627776 := root129_rdn_cert (71326770568 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71326770568 : Int) * 137438953472 = (8915846321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082P02AtanRatio) = q11EdgeS004G001082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082P02AtanUp_exact : rup q11EdgeS004G001082P02AtanRatio = q11EdgeS004G001082P02AtanUp := by
  have hBridge1 : q11EdgeS004G001082P02AtanRatio = N3.frac (2609597637517025039771) (40227293671081899840916) := rfl
  have hInt2 : 0 < (40227293671081899840916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71326770569 : Int)-1) * 40227293671081899840916 < (2609597637517025039771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17931082100992117319007 rfl
  have hInt4 : (2609597637517025039771 : Int) * 1099511627776 ≤ (71326770569 : Int) * 40227293671081899840916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22296211570089782521908 rfl
  have hBridge5 : (rup q11EdgeS004G001082P02AtanRatio) = N3.frac (71326770569) 1099511627776 := root129_rup_cert (71326770569 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P02AtanUp = N3.frac (71326770569) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71326770569 : Int) * 1099511627776 = (71326770569 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082P02AtanRatio) = q11EdgeS004G001082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082P02AtanH0 : Rat := ((8321345048530418078079222170895263044256538635496363129957458976671751168986357118056899915471941431925726183713317 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G001082P02AtanH1 : Rat := ((146678353416818105790174091765215631430028742085204014902560047981772895630211236132514068923 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G001082P02AtanH2 : Rat := ((4656816472659395120908265326263852369973394546091536099392693296191077 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G001082P02AtanH3 : Rat := ((35209157804397930005105514439125736614609061759 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G001082P02AtanH4 : Rat := ((207068694405687186287255 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G001082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P02AtanP1 : Rat := ((79492315619689235041 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G001082P02AtanP2 : Rat := ((6319028242580289131991167855699742271681 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G001082P02AtanP3 : Rat := ((502314187468922534318372448631371147746083191633850487173921 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G001082P02AtanP4 : Rat := ((39930117930527337391492446226165567203047639027291891916861407275287286414565761 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G001082P02AtanP5 : Rat := ((3174137537264891455501199545403384853480699500234250021904710622251925331199412683381643034280031201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G001082P02AtanP6 : Rat := ((252319542932563852404114054586498108388037118718544116087759553150363677081945762122783450091787543414438990129302514241 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G001082P02AtanH6_exact : hsum (-q11EdgeS004G001082P02AtanDown ^ 2) 6 0 = q11EdgeS004G001082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge8 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (-79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082P02AtanH5_exact : hsum (-q11EdgeS004G001082P02AtanDown ^ 2) 5 1 = q11EdgeS004G001082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge8 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (-79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-79492315619689235041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH6)) = q11EdgeS004G001082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P02AtanDown ^ 2) 5 0 q11EdgeS004G001082P02AtanH6 q11EdgeS004G001082P02AtanH5 q11EdgeS004G001082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c29eacb957ddcf50 : q11EdgeS004G001082P02AtanH4 = N3.frac (207068694405687186287255) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanH4_exact : hsum (-q11EdgeS004G001082P02AtanDown ^ 2) 4 2 = q11EdgeS004G001082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge8 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (-79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P02AtanH4 = N3.frac (207068694405687186287255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c29eacb957ddcf50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-79492315619689235041 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-79492315619689235041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH5) = N3.frac (-79492315619689235041) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-79492315619689235041 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207068694405687186287255 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH5)) = N3.frac (207068694405687186287255) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207068694405687186287255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207068694405687186287255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH5)) = q11EdgeS004G001082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P02AtanDown ^ 2) 4 1 q11EdgeS004G001082P02AtanH5 q11EdgeS004G001082P02AtanH4 q11EdgeS004G001082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b4be22b4c5a5aac6 : q11EdgeS004G001082P02AtanH3 = N3.frac (35209157804397930005105514439125736614609061759) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanH3_exact : hsum (-q11EdgeS004G001082P02AtanDown ^ 2) 3 3 = q11EdgeS004G001082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge8 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (-79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P02AtanH3 = N3.frac (35209157804397930005105514439125736614609061759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b4be22b4c5a5aac6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P02AtanH4 = N3.frac (207068694405687186287255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c29eacb957ddcf50
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-79492315619689235041 : Int) * (207068694405687186287255 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-16460370010653864441009043535609715837702455 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH4) = N3.frac (-16460370010653864441009043535609715837702455) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-16460370010653864441009043535609715837702455 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35209157804397930005105514439125736614609061759 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH4)) = N3.frac (35209157804397930005105514439125736614609061759) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35209157804397930005105514439125736614609061759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35209157804397930005105514439125736614609061759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH4)) = q11EdgeS004G001082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P02AtanDown ^ 2) 3 2 q11EdgeS004G001082P02AtanH4 q11EdgeS004G001082P02AtanH3 q11EdgeS004G001082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_04d17e322fbb2a24 : q11EdgeS004G001082P02AtanH2 = N3.frac (4656816472659395120908265326263852369973394546091536099392693296191077) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanH2_exact : hsum (-q11EdgeS004G001082P02AtanDown ^ 2) 2 4 = q11EdgeS004G001082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge8 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (-79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P02AtanH2 = N3.frac (4656816472659395120908265326263852369973394546091536099392693296191077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_04d17e322fbb2a24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P02AtanH3 = N3.frac (35209157804397930005105514439125736614609061759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b4be22b4c5a5aac6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-79492315619689235041 : Int) * (35209157804397930005105514439125736614609061759 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2798857484890644703559007512459728846848145022723616591701435897119 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH3) = N3.frac (-2798857484890644703559007512459728846848145022723616591701435897119) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2798857484890644703559007512459728846848145022723616591701435897119 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4656816472659395120908265326263852369973394546091536099392693296191077 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH3)) = N3.frac (4656816472659395120908265326263852369973394546091536099392693296191077) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4656816472659395120908265326263852369973394546091536099392693296191077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4656816472659395120908265326263852369973394546091536099392693296191077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH3)) = q11EdgeS004G001082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P02AtanDown ^ 2) 2 3 q11EdgeS004G001082P02AtanH3 q11EdgeS004G001082P02AtanH2 q11EdgeS004G001082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aac911a7fc8083ff : q11EdgeS004G001082P02AtanH1 = N3.frac (146678353416818105790174091765215631430028742085204014902560047981772895630211236132514068923) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanH1_exact : hsum (-q11EdgeS004G001082P02AtanDown ^ 2) 1 5 = q11EdgeS004G001082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge8 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (-79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P02AtanH1 = N3.frac (146678353416818105790174091765215631430028742085204014902560047981772895630211236132514068923) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_aac911a7fc8083ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P02AtanH2 = N3.frac (4656816472659395120908265326263852369973394546091536099392693296191077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_04d17e322fbb2a24
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-79492315619689235041 : Int) * (4656816472659395120908265326263852369973394546091536099392693296191077 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-370181124827608562329331366836354570874132582555758190236340705996504446454632345099929157 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH2) = N3.frac (-370181124827608562329331366836354570874132582555758190236340705996504446454632345099929157) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-370181124827608562329331366836354570874132582555758190236340705996504446454632345099929157 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146678353416818105790174091765215631430028742085204014902560047981772895630211236132514068923 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH2)) = N3.frac (146678353416818105790174091765215631430028742085204014902560047981772895630211236132514068923) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146678353416818105790174091765215631430028742085204014902560047981772895630211236132514068923 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146678353416818105790174091765215631430028742085204014902560047981772895630211236132514068923 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH2)) = q11EdgeS004G001082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P02AtanDown ^ 2) 1 4 q11EdgeS004G001082P02AtanH2 q11EdgeS004G001082P02AtanH1 q11EdgeS004G001082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_229f890642230196 : q11EdgeS004G001082P02AtanH0 = N3.frac (8321345048530418078079222170895263044256538635496363129957458976671751168986357118056899915471941431925726183713317) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanH0_exact : hsum (-q11EdgeS004G001082P02AtanDown ^ 2) 0 6 = q11EdgeS004G001082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge8 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (-79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P02AtanH0 = N3.frac (8321345048530418078079222170895263044256538635496363129957458976671751168986357118056899915471941431925726183713317) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_229f890642230196
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P02AtanH1 = N3.frac (146678353416818105790174091765215631430028742085204014902560047981772895630211236132514068923) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_aac911a7fc8083ff
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-79492315619689235041 : Int) * (146678353416818105790174091765215631430028742085204014902560047981772895630211236132514068923 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-11659801964386027789117303408791022796763157238181102491322556879971605564291976703258322636959489424064220730843 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH1) = N3.frac (-11659801964386027789117303408791022796763157238181102491322556879971605564291976703258322636959489424064220730843) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-11659801964386027789117303408791022796763157238181102491322556879971605564291976703258322636959489424064220730843 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8321345048530418078079222170895263044256538635496363129957458976671751168986357118056899915471941431925726183713317 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH1)) = N3.frac (8321345048530418078079222170895263044256538635496363129957458976671751168986357118056899915471941431925726183713317) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8321345048530418078079222170895263044256538635496363129957458976671751168986357118056899915471941431925726183713317 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8321345048530418078079222170895263044256538635496363129957458976671751168986357118056899915471941431925726183713317 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P02AtanDown ^ 2)) * q11EdgeS004G001082P02AtanH1)) = q11EdgeS004G001082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P02AtanDown ^ 2) 0 5 q11EdgeS004G001082P02AtanH1 q11EdgeS004G001082P02AtanH0 q11EdgeS004G001082P02AtanH1_exact hBridge33
theorem q11EdgeS004G001082P02AtanP0_exact : (q11EdgeS004G001082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G001082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_56fe14db16890313 : q11EdgeS004G001082P02AtanP1 = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanP1_exact : (q11EdgeS004G001082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G001082P02AtanP1 = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_56fe14db16890313
  have hBridge2 : q11EdgeS004G001082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge10 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (79492315619689235041 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P02AtanP0 * (q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79492315619689235041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (79492315619689235041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P02AtanP0 * (q11EdgeS004G001082P02AtanDown ^ 2)) = q11EdgeS004G001082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P02AtanDown ^ 2) 0 q11EdgeS004G001082P02AtanP0 q11EdgeS004G001082P02AtanP1 q11EdgeS004G001082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bab53cea64d7eb46 : q11EdgeS004G001082P02AtanP2 = N3.frac (6319028242580289131991167855699742271681) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanP2_exact : (q11EdgeS004G001082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G001082P02AtanP2 = N3.frac (6319028242580289131991167855699742271681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bab53cea64d7eb46
  have hBridge2 : q11EdgeS004G001082P02AtanP1 = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_56fe14db16890313
  have hBridge3 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge10 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79492315619689235041 : Int) * (79492315619689235041 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (6319028242580289131991167855699742271681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P02AtanP1 * (q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (6319028242580289131991167855699742271681) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6319028242580289131991167855699742271681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (6319028242580289131991167855699742271681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P02AtanP1 * (q11EdgeS004G001082P02AtanDown ^ 2)) = q11EdgeS004G001082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P02AtanDown ^ 2) 1 q11EdgeS004G001082P02AtanP1 q11EdgeS004G001082P02AtanP2 q11EdgeS004G001082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e4ea74c6b6f5c86b : q11EdgeS004G001082P02AtanP3 = N3.frac (502314187468922534318372448631371147746083191633850487173921) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanP3_exact : (q11EdgeS004G001082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G001082P02AtanP3 = N3.frac (502314187468922534318372448631371147746083191633850487173921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e4ea74c6b6f5c86b
  have hBridge2 : q11EdgeS004G001082P02AtanP2 = N3.frac (6319028242580289131991167855699742271681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bab53cea64d7eb46
  have hBridge3 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge10 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6319028242580289131991167855699742271681 : Int) * (79492315619689235041 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (502314187468922534318372448631371147746083191633850487173921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P02AtanP2 * (q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (502314187468922534318372448631371147746083191633850487173921) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (502314187468922534318372448631371147746083191633850487173921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (502314187468922534318372448631371147746083191633850487173921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P02AtanP2 * (q11EdgeS004G001082P02AtanDown ^ 2)) = q11EdgeS004G001082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P02AtanDown ^ 2) 2 q11EdgeS004G001082P02AtanP2 q11EdgeS004G001082P02AtanP3 q11EdgeS004G001082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7e40f435426787c4 : q11EdgeS004G001082P02AtanP4 = N3.frac (39930117930527337391492446226165567203047639027291891916861407275287286414565761) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanP4_exact : (q11EdgeS004G001082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G001082P02AtanP4 = N3.frac (39930117930527337391492446226165567203047639027291891916861407275287286414565761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7e40f435426787c4
  have hBridge2 : q11EdgeS004G001082P02AtanP3 = N3.frac (502314187468922534318372448631371147746083191633850487173921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e4ea74c6b6f5c86b
  have hBridge3 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge10 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (502314187468922534318372448631371147746083191633850487173921 : Int) * (79492315619689235041 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (39930117930527337391492446226165567203047639027291891916861407275287286414565761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P02AtanP3 * (q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (39930117930527337391492446226165567203047639027291891916861407275287286414565761) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39930117930527337391492446226165567203047639027291891916861407275287286414565761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (39930117930527337391492446226165567203047639027291891916861407275287286414565761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P02AtanP3 * (q11EdgeS004G001082P02AtanDown ^ 2)) = q11EdgeS004G001082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P02AtanDown ^ 2) 3 q11EdgeS004G001082P02AtanP3 q11EdgeS004G001082P02AtanP4 q11EdgeS004G001082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b5561b005a0bfce4 : q11EdgeS004G001082P02AtanP5 = N3.frac (3174137537264891455501199545403384853480699500234250021904710622251925331199412683381643034280031201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanP5_exact : (q11EdgeS004G001082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G001082P02AtanP5 = N3.frac (3174137537264891455501199545403384853480699500234250021904710622251925331199412683381643034280031201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b5561b005a0bfce4
  have hBridge2 : q11EdgeS004G001082P02AtanP4 = N3.frac (39930117930527337391492446226165567203047639027291891916861407275287286414565761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7e40f435426787c4
  have hBridge3 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge10 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39930117930527337391492446226165567203047639027291891916861407275287286414565761 : Int) * (79492315619689235041 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (3174137537264891455501199545403384853480699500234250021904710622251925331199412683381643034280031201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P02AtanP4 * (q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (3174137537264891455501199545403384853480699500234250021904710622251925331199412683381643034280031201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3174137537264891455501199545403384853480699500234250021904710622251925331199412683381643034280031201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (3174137537264891455501199545403384853480699500234250021904710622251925331199412683381643034280031201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P02AtanP4 * (q11EdgeS004G001082P02AtanDown ^ 2)) = q11EdgeS004G001082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P02AtanDown ^ 2) 4 q11EdgeS004G001082P02AtanP4 q11EdgeS004G001082P02AtanP5 q11EdgeS004G001082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b1c9499484f10a14 : q11EdgeS004G001082P02AtanP6 = N3.frac (252319542932563852404114054586498108388037118718544116087759553150363677081945762122783450091787543414438990129302514241) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanP6_exact : (q11EdgeS004G001082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G001082P02AtanP6 = N3.frac (252319542932563852404114054586498108388037118718544116087759553150363677081945762122783450091787543414438990129302514241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b1c9499484f10a14
  have hBridge2 : q11EdgeS004G001082P02AtanP5 = N3.frac (3174137537264891455501199545403384853480699500234250021904710622251925331199412683381643034280031201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b5561b005a0bfce4
  have hBridge3 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8915846321 : Int) * (8915846321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (79492315619689235041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P02AtanDown ^ 2) = (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanDown) := pow_two q11EdgeS004G001082P02AtanDown
  have hBridge10 : (q11EdgeS004G001082P02AtanDown ^ 2) = N3.frac (79492315619689235041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3174137537264891455501199545403384853480699500234250021904710622251925331199412683381643034280031201 : Int) * (79492315619689235041 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (252319542932563852404114054586498108388037118718544116087759553150363677081945762122783450091787543414438990129302514241 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P02AtanP5 * (q11EdgeS004G001082P02AtanDown ^ 2)) = N3.frac (252319542932563852404114054586498108388037118718544116087759553150363677081945762122783450091787543414438990129302514241) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252319542932563852404114054586498108388037118718544116087759553150363677081945762122783450091787543414438990129302514241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (252319542932563852404114054586498108388037118718544116087759553150363677081945762122783450091787543414438990129302514241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P02AtanP5 * (q11EdgeS004G001082P02AtanDown ^ 2)) = q11EdgeS004G001082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P02AtanDown ^ 2) 5 q11EdgeS004G001082P02AtanP5 q11EdgeS004G001082P02AtanP6 q11EdgeS004G001082P02AtanP5_exact hBridge19
def q11EdgeS004G001082P02AtanSeries : QI := ⟨((18218773480369641365713646565712739566131821742727007498318909483685606082171646468428433009726471030328390168161728167840742029027795979785947625479 : Rat) / (45045 * 2 ^ 481)), ((18218773480625441723983752239356698628808239989926606339660509768039403039647360273394001186673355931278832528401694365624730758609885725702197037049 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G001082P02AtanShifted : QI := ⟨((8308044702898958036553181923547730887852889802554659100030564871799046568424709054715932646382776580048703768014367402928854333610350366940937535600525162533819223 : Rat) / (4295825958251953125 * 2 ^ 481)), ((8308044702923353059787795564088797490838916035852362990479266987592195702053317444184208446787080156554719461096218044288905140231095529068389549362798394349776041 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G001082P02AtanPositive : QI := ⟨((33822247316469623539355514281779333991380685446962554404760964296145574932898679559567769357889868408850529832589725612330713447379019999822473096819951317353960279 : Rat) / (4295825958251953125 * 2 ^ 481)), ((33822247316494018562724232806896229022694829095894445207977501650716212417863243306822533567312818552089256543673604714995328161730214610848550917452182988817231017 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G001082P02AtanValue : QI := ⟨((1386524969601 : Rat) / 1099511627776), ((1386524969603 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_00f5b2c3b7980797 : q11EdgeS004G001082P02AtanSeries.lo = N3.frac (18218773480369641365713646565712739566131821742727007498318909483685606082171646468428433009726471030328390168161728167840742029027795979785947625479) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e11520f783dc994 : q11EdgeS004G001082P02AtanSeries.hi = N3.frac (18218773480625441723983752239356698628808239989926606339660509768039403039647360273394001186673355931278832528401694365624730758609885725702197037049) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanSeries_exact : atser q11EdgeS004G001082P02AtanRatio = q11EdgeS004G001082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082P02AtanRatio q11EdgeS004G001082P02AtanDown q11EdgeS004G001082P02AtanUp q11EdgeS004G001082P02AtanH0 q11EdgeS004G001082P02AtanP6 q11EdgeS004G001082P02AtanSeries
    q11EdgeS004G001082P02AtanDown_exact q11EdgeS004G001082P02AtanUp_exact q11EdgeS004G001082P02AtanH0_exact q11EdgeS004G001082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P02AtanDown = N3.frac (8915846321) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G001082P02AtanUp = N3.frac (71326770569) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082P02AtanH0 = N3.frac (8321345048530418078079222170895263044256538635496363129957458976671751168986357118056899915471941431925726183713317) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_229f890642230196
  have hBridge7 : q11EdgeS004G001082P02AtanP6 = N3.frac (252319542932563852404114054586498108388037118718544116087759553150363677081945762122783450091787543414438990129302514241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b1c9499484f10a14
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (8915846321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8915846321 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G001082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8915846321 : Int) * (8321345048530418078079222170895263044256538635496363129957458976671751168986357118056899915471941431925726183713317 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (74191833636711494478034523738918164289461920173484609221111255503667257484634461410219773780025719994562457740313747493156757 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanH0) = N3.frac (74191833636711494478034523738918164289461920173484609221111255503667257484634461410219773780025719994562457740313747493156757) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8915846321 : Int) * (252319542932563852404114054586498108388037118718544116087759553150363677081945762122783450091787543414438990129302514241 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2249642268571700974554807298849422335944939985338171791897247925088273950123098138743959973780551081265253648423297135891669957361 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanP6) = N3.frac (2249642268571700974554807298849422335944939985338171791897247925088273950123098138743959973780551081265253648423297135891669957361) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2249642268571700974554807298849422335944939985338171791897247925088273950123098138743959973780551081265253648423297135891669957361 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2249642268571700974554807298849422335944939985338171791897247925088273950123098138743959973780551081265253648423297135891669957361 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanP6) / (13 : Rat)) = N3.frac (2249642268571700974554807298849422335944939985338171791897247925088273950123098138743959973780551081265253648423297135891669957361) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((74191833636711494478034523738918164289461920173484609221111255503667257484634461410219773780025719994562457740313747493156757 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2249642268571700974554807298849422335944939985338171791897247925088273950123098138743959973780551081265253648423297135891669957361 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18218773480369641365713646565712739566131821742727007498318909483685606082171646468428433009726471030328390168161728167840742029027795979785947625479 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanH0) - ((q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanP6) / (13 : Rat))) = N3.frac (18218773480369641365713646565712739566131821742727007498318909483685606082171646468428433009726471030328390168161728167840742029027795979785947625479) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((74191833636711494478034523738918164289461920173484609221111255503667257484634461410219773780025719994562457740313747493156757 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2249642268571700974554807298849422335944939985338171791897247925088273950123098138743959973780551081265253648423297135891669957361 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18218773480369656955734567767600493230946402769223795596753007877216123930099767330166907362796572525971008467380721336048525602476947709058752137209 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanH0) + ((q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanP6) / (13 : Rat))) = N3.frac (18218773480369656955734567767600493230946402769223795596753007877216123930099767330166907362796572525971008467380721336048525602476947709058752137209) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((71326770569 : Int) * 137438953472 - (8915846321 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G001082P02AtanUp - q11EdgeS004G001082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18218773480369656955734567767600493230946402769223795596753007877216123930099767330166907362796572525971008467380721336048525602476947709058752137209 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18218773480625441723983752239356698628808239989926606339660509768039403039647360273394001186673355931278832528401694365624730758609885725702197037049 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanH0) + ((q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P02AtanUp - q11EdgeS004G001082P02AtanDown)) = N3.frac (18218773480625441723983752239356698628808239989926606339660509768039403039647360273394001186673355931278832528401694365624730758609885725702197037049) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G001082P02AtanSeries.lo = N3.frac (18218773480369641365713646565712739566131821742727007498318909483685606082171646468428433009726471030328390168161728167840742029027795979785947625479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_00f5b2c3b7980797
  have hBridge52 : q11EdgeS004G001082P02AtanSeries.hi = N3.frac (18218773480625441723983752239356698628808239989926606339660509768039403039647360273394001186673355931278832528401694365624730758609885725702197037049) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0e11520f783dc994
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18218773480369641365713646565712739566131821742727007498318909483685606082171646468428433009726471030328390168161728167840742029027795979785947625479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (18218773480369641365713646565712739566131821742727007498318909483685606082171646468428433009726471030328390168161728167840742029027795979785947625479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanH0) - ((q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanP6) / (13 : Rat))) = q11EdgeS004G001082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18218773480625441723983752239356698628808239989926606339660509768039403039647360273394001186673355931278832528401694365624730758609885725702197037049 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (18218773480625441723983752239356698628808239989926606339660509768039403039647360273394001186673355931278832528401694365624730758609885725702197037049 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanH0) + ((q11EdgeS004G001082P02AtanDown * q11EdgeS004G001082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P02AtanUp - q11EdgeS004G001082P02AtanDown)) = q11EdgeS004G001082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_14d03f2401a3b137 : q11EdgeS004G001082P02AtanShifted.lo = N3.frac (8308044702898958036553181923547730887852889802554659100030564871799046568424709054715932646382776580048703768014367402928854333610350366940937535600525162533819223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ea24adca4f56bde : q11EdgeS004G001082P02AtanShifted.hi = N3.frac (8308044702923353059787795564088797490838916035852362990479266987592195702053317444184208446787080156554719461096218044288905140231095529068389549362798394349776041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanShifted_exact : atanS q11EdgeS004G001082P02AtanReduced = q11EdgeS004G001082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082P02AtanReduced q11EdgeS004G001082P02AtanRatio q11EdgeS004G001082P02AtanIndex q11EdgeS004G001082P02AtanSeries q11EdgeS004G001082P02AtanShifted
    q11EdgeS004G001082P02AtanIndex_exact q11EdgeS004G001082P02AtanRatio_exact q11EdgeS004G001082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082P02AtanSeries.lo = N3.frac (18218773480369641365713646565712739566131821742727007498318909483685606082171646468428433009726471030328390168161728167840742029027795979785947625479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_00f5b2c3b7980797
  have hBridge9 : q11EdgeS004G001082P02AtanSeries.hi = N3.frac (18218773480625441723983752239356698628808239989926606339660509768039403039647360273394001186673355931278832528401694365624730758609885725702197037049) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0e11520f783dc994
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (18218773480369641365713646565712739566131821742727007498318909483685606082171646468428433009726471030328390168161728167840742029027795979785947625479 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (8308044702898958036553181923547730887852889802554659100030564871799046568424709054715932646382776580048703768014367402928854333610350366940937535600525162533819223 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G001082P02AtanSeries.lo) = N3.frac (8308044702898958036553181923547730887852889802554659100030564871799046568424709054715932646382776580048703768014367402928854333610350366940937535600525162533819223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (18218773480625441723983752239356698628808239989926606339660509768039403039647360273394001186673355931278832528401694365624730758609885725702197037049 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (8308044702923353059787795564088797490838916035852362990479266987592195702053317444184208446787080156554719461096218044288905140231095529068389549362798394349776041 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G001082P02AtanSeries.hi) = N3.frac (8308044702923353059787795564088797490838916035852362990479266987592195702053317444184208446787080156554719461096218044288905140231095529068389549362798394349776041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082P02AtanShifted.lo = N3.frac (8308044702898958036553181923547730887852889802554659100030564871799046568424709054715932646382776580048703768014367402928854333610350366940937535600525162533819223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_14d03f2401a3b137
  have hBridge21 : q11EdgeS004G001082P02AtanShifted.hi = N3.frac (8308044702923353059787795564088797490838916035852362990479266987592195702053317444184208446787080156554719461096218044288905140231095529068389549362798394349776041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6ea24adca4f56bde
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8308044702898958036553181923547730887852889802554659100030564871799046568424709054715932646382776580048703768014367402928854333610350366940937535600525162533819223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (8308044702898958036553181923547730887852889802554659100030564871799046568424709054715932646382776580048703768014367402928854333610350366940937535600525162533819223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G001082P02AtanSeries.lo) = q11EdgeS004G001082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8308044702923353059787795564088797490838916035852362990479266987592195702053317444184208446787080156554719461096218044288905140231095529068389549362798394349776041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (8308044702923353059787795564088797490838916035852362990479266987592195702053317444184208446787080156554719461096218044288905140231095529068389549362798394349776041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G001082P02AtanSeries.hi) = q11EdgeS004G001082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_351f3b8f126351d5 : q11EdgeS004G001082P02AtanPositive.lo = N3.frac (33822247316469623539355514281779333991380685446962554404760964296145574932898679559567769357889868408850529832589725612330713447379019999822473096819951317353960279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3c126bc7c4e2047 : q11EdgeS004G001082P02AtanPositive.hi = N3.frac (33822247316494018562724232806896229022694829095894445207977501650716212417863243306822533567312818552089256543673604714995328161730214610848550917452182988817231017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P02AtanPositive_exact : atanP q11EdgeS004G001082P02AtanMagnitude = q11EdgeS004G001082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082P02AtanMagnitude q11EdgeS004G001082P02AtanReduced q11EdgeS004G001082P02AtanShifted q11EdgeS004G001082P02AtanPositive
    q11EdgeS004G001082P02AtanReduced_exact q11EdgeS004G001082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P02AtanMagnitude = N3.frac (9311739826282974960229) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (1 : Int) * 2980334365950000000000 < (9311739826282974960229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6331405460332974960228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082P02AtanShifted.lo = N3.frac (8308044702898958036553181923547730887852889802554659100030564871799046568424709054715932646382776580048703768014367402928854333610350366940937535600525162533819223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_14d03f2401a3b137
  have hBridge24 : q11EdgeS004G001082P02AtanShifted.hi = N3.frac (8308044702923353059787795564088797490838916035852362990479266987592195702053317444184208446787080156554719461096218044288905140231095529068389549362798394349776041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6ea24adca4f56bde
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (8308044702923353059787795564088797490838916035852362990479266987592195702053317444184208446787080156554719461096218044288905140231095529068389549362798394349776041 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (33822247316469623539355514281779333991380685446962554404760964296145574932898679559567769357889868408850529832589725612330713447379019999822473096819951317353960279 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P02AtanShifted.hi) = N3.frac (33822247316469623539355514281779333991380685446962554404760964296145574932898679559567769357889868408850529832589725612330713447379019999822473096819951317353960279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (8308044702898958036553181923547730887852889802554659100030564871799046568424709054715932646382776580048703768014367402928854333610350366940937535600525162533819223 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (33822247316494018562724232806896229022694829095894445207977501650716212417863243306822533567312818552089256543673604714995328161730214610848550917452182988817231017 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P02AtanShifted.lo) = N3.frac (33822247316494018562724232806896229022694829095894445207977501650716212417863243306822533567312818552089256543673604714995328161730214610848550917452182988817231017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082P02AtanPositive.lo = N3.frac (33822247316469623539355514281779333991380685446962554404760964296145574932898679559567769357889868408850529832589725612330713447379019999822473096819951317353960279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_351f3b8f126351d5
  have hBridge46 : q11EdgeS004G001082P02AtanPositive.hi = N3.frac (33822247316494018562724232806896229022694829095894445207977501650716212417863243306822533567312818552089256543673604714995328161730214610848550917452182988817231017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e3c126bc7c4e2047
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (33822247316469623539355514281779333991380685446962554404760964296145574932898679559567769357889868408850529832589725612330713447379019999822473096819951317353960279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (33822247316469623539355514281779333991380685446962554404760964296145574932898679559567769357889868408850529832589725612330713447379019999822473096819951317353960279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P02AtanShifted.hi) = q11EdgeS004G001082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (33822247316494018562724232806896229022694829095894445207977501650716212417863243306822533567312818552089256543673604714995328161730214610848550917452182988817231017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (33822247316494018562724232806896229022694829095894445207977501650716212417863243306822533567312818552089256543673604714995328161730214610848550917452182988817231017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P02AtanShifted.lo) = q11EdgeS004G001082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082P02AtanValue_exact : atanI q11EdgeS004G001082P02AtanArgument = q11EdgeS004G001082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082P02AtanArgument q11EdgeS004G001082P02AtanMagnitude q11EdgeS004G001082P02AtanPositive q11EdgeS004G001082P02AtanValue
    q11EdgeS004G001082P02AtanMagnitude_exact q11EdgeS004G001082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P02AtanArgument = N3.frac (9311739826282974960229) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (0 : Int) * 2980334365950000000000 ≤ (9311739826282974960229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9311739826282974960229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P02AtanPositive.lo = N3.frac (33822247316469623539355514281779333991380685446962554404760964296145574932898679559567769357889868408850529832589725612330713447379019999822473096819951317353960279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_351f3b8f126351d5
  have hBridge10 : q11EdgeS004G001082P02AtanPositive.hi = N3.frac (33822247316494018562724232806896229022694829095894445207977501650716212417863243306822533567312818552089256543673604714995328161730214610848550917452182988817231017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e3c126bc7c4e2047
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1386524969601 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (33822247316469623539355514281779333991380685446962554404760964296145574932898679559567769357889868408850529832589725612330713447379019999822473096819951317353960279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4738518007786512770872782145185966169709760654264578797655224507252100374344416162768309424229747606139774340071119558474302411401407849643138136928423523337109504 rfl
  have hInt13 : (33822247316469623539355514281779333991380685446962554404760964296145574932898679559567769357889868408850529832589725612330713447379019999822473096819951317353960279 : Int) * 1099511627776 < ((1386524969601 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22082458907379172894750700981651416383857287101233091469535847050045581429384897183773894176175944654773007206018770221250858962590280079819645863071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS004G001082P02AtanPositive.lo) = N3.frac (1386524969601) 1099511627776 := root129_rdn_cert (1386524969601 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1386524969603 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (33822247316494018562724232806896229022694829095894445207977501650716212417863243306822533567312818552089256543673604714995328161730214610848550917452182988817231017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4740152946394091695692495577489159464738253700865991856734647617344629992419150089919775468328822010673766237141973350912395536851702068375956679050480458705928191 rfl
  have hInt17 : (33822247316494018562724232806896229022694829095894445207977501650716212417863243306822533567312818552089256543673604714995328161730214610848550917452182988817231017 : Int) * 1099511627776 ≤ (1386524969603 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22080823968771593969930987549348223088828794054631678410456423939953051811310163256622428132076870250239015308947916428812765837139985861086827320949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS004G001082P02AtanPositive.hi) = N3.frac (1386524969603) 1099511627776 := root129_rup_cert (1386524969603 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082P02AtanValue.lo = N3.frac (1386524969601) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G001082P02AtanValue.hi = N3.frac (1386524969603) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1386524969601 : Int) * 1099511627776 = (1386524969601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082P02AtanPositive.lo) = q11EdgeS004G001082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1386524969603 : Int) * 1099511627776 = (1386524969603 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082P02AtanPositive.hi) = q11EdgeS004G001082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082P02 : EV := ⟨⟨((8299904653 : Rat) / 549755813888), ((16599809311 : Rat) / 1099511627776)⟩, ⟨((665254900897 : Rat) / 1099511627776), ((1330509801797 : Rat) / 2199023255552)⟩, ⟨((1386524969601 : Rat) / 1099511627776), ((1386524969603 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G001082P02AtU_exact : edge q11EdgeS004G001082P02U q11EdgeS004G001082Y = q11EdgeS004G001082P02 := by
  refine q11Edge082_exact q11EdgeS004G001082P02U q11EdgeS004G001082Y q11EdgeS004G001082P02LogArgument q11EdgeS004G001082P02AtanArgument q11EdgeS004G001082P02LogValue q11EdgeS004G001082P02AtanValue q11EdgeS004G001082P02
    q11EdgeS004G001082P02LogArgument_exact q11EdgeS004G001082P02AtanArgument_exact q11EdgeS004G001082P02LogValue_exact q11EdgeS004G001082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P02U = N3.frac (9311739826282974960229) (5338757572619232605000) := rfl
  have hBridge5 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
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
  have hInt17 : 0 < (5338757572619232605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5338757572619232604999 rfl
  have hInt18 : (0 : Int) * 5338757572619232605000 ≤ (9311739826282974960229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9311739826282974960229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082P02LogValue.lo = N3.frac (665254900897) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G001082P02LogValue.hi = N3.frac (1330509801797) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (665254900897 : Int) * (1099511627776 : Int) = (665254900897 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.lo) = N3.frac (665254900897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1330509801797 : Int) * (2199023255552 : Int) = (1330509801797 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.hi) = N3.frac (1330509801797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082P02AtanValue.lo = N3.frac (1386524969601) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G001082P02AtanValue.hi = N3.frac (1386524969603) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((665254900897 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-434256726879 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.lo) - (1 : Rat)) = N3.frac (-434256726879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5870026028972018969367522836480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9311739826282974960229 : Int) * (-434256726879 : Int) * (5870026028972018969367522836480000 : Int) = (-4043685658510472763071760740295291 : Int) * 5338757572619232605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.lo) - (1 : Rat))) = N3.frac (-4043685658510472763071760740295291) (5870026028972018969367522836480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (1386524969601 : Int) * (9171915670268779639636754432 : Int) = (6456731275233811499196796875 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082P02AtanValue.lo) = N3.frac (6456731275233811499196796875) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5870026028972018969367522836480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5870026028972018969367522836480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4043685658510472763071760740295291 : Int) * 9171915670268779639636754432 + (6456731275233811499196796875 : Int) * 5870026028972018969367522836480000) * (5870026028972018969367522836480000 : Int) = (88622357639166596414189259704709 : Int) * 5870026028972018969367522836480000 * 9171915670268779639636754432 := rfl
  have hBridge57 : ((q11EdgeS004G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P02AtanValue.lo)) = N3.frac (88622357639166596414189259704709) (5870026028972018969367522836480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1330509801797 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-868513453755 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.hi) - (1 : Rat)) = N3.frac (-868513453755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2348010411588807587747009134592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9311739826282974960229 : Int) * (-868513453755 : Int) * (2348010411588807587747009134592000 : Int) = (-1617474263398602061332934511141979 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1617474263398602061332934511141979) (2348010411588807587747009134592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (1386524969603 : Int) * (9171915670268779639636754432 : Int) = (6456731275243125044090390625 : Int) * 1067751514523846521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082P02AtanValue.hi) = N3.frac (6456731275243125044090390625) (9171915670268779639636754432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2348010411588807587747009134592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9171915670268779639636754432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2348010411588807587747009134592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1617474263398602061332934511141979 : Int) * 9171915670268779639636754432 + (6456731275243125044090390625 : Int) * 2348010411588807587747009134592000) * (2348010411588807587747009134592000 : Int) = (35448943063637949954205488858021 : Int) * 2348010411588807587747009134592000 * 9171915670268779639636754432 := rfl
  have hBridge77 : ((q11EdgeS004G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P02AtanValue.hi)) = N3.frac (35448943063637949954205488858021) (2348010411588807587747009134592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5870026028972018969367522836480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (16599809306 : Int) * 5870026028972018969367522836480000 ≤ (88622357639166596414189259704709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2994946774095343126092777399517184 rfl
  have hInt80 : (88622357639166596414189259704709 : Int) * 1099511627776 < ((16599809306 : Int)+1) * 5870026028972018969367522836480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2875079254876675843274745436962815 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P02AtanValue.lo))) = N3.frac (16599809306) 1099511627776 := root129_rdn_cert (16599809306 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2348010411588807587747009134592000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((16599809311 : Int)-1) * 2348010411588807587747009134592000 < (35448943063637949954205488858021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570486623594657554021176412471295 rfl
  have hInt84 : (35448943063637949954205488858021 : Int) * 1099511627776 ≤ (16599809311 : Int) * 2348010411588807587747009134592000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1777523787994150033725832722120704 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P02AtanValue.hi))) = N3.frac (16599809311) 1099511627776 := root129_rup_cert (16599809311 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082P02.g.lo = N3.frac (8299904653) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (16599809306 : Int) * 549755813888 = (8299904653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P02AtanValue.lo))) = q11EdgeS004G001082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082P02.g.hi = N3.frac (16599809311) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16599809311 : Int) * 1099511627776 = (16599809311 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P02AtanValue.hi))) = q11EdgeS004G001082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082P02.l.lo = N3.frac (665254900897) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (665254900897 : Int) * 1099511627776 = (665254900897 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.lo) = q11EdgeS004G001082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082P02.l.hi = N3.frac (1330509801797) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1330509801797 : Int) * 2199023255552 = (1330509801797 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P02LogValue.hi) = q11EdgeS004G001082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082P02.a.lo = N3.frac (1386524969601) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1386524969601 : Int) * 1099511627776 = (1386524969601 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G001082P02AtanValue.lo = q11EdgeS004G001082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082P02.a.hi = N3.frac (1386524969603) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1386524969603 : Int) * 1099511627776 = (1386524969603 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G001082P02AtanValue.hi = q11EdgeS004G001082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082P02_exact : edge (q11EdgeS004G001082X - pinnedEdge 2) q11EdgeS004G001082Y = q11EdgeS004G001082P02 := by
  rw [q11EdgeS004G001082P02U_exact]
  exact q11EdgeS004G001082P02AtU_exact

end Li2Lean.P0.Q11Data
end
