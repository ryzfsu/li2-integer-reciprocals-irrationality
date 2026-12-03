/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G015.Coordinates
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
def q11EdgeS000G015082P01U : Rat := ((5078314412433142345727 : Rat) / 2500353365511914802500)
def q11EdgeS000G015082P01LogArgument : Rat := ((25793909981728752817169058726709887995158529 : Rat) / 6251766952426759023310427590018614006250000)
def q11EdgeS000G015082P01AtanArgument : Rat := ((5078314412433142345727 : Rat) / 68064015475000000000)
theorem q11EdgeS000G015082P01U_exact : q11EdgeS000G015082X - pinnedEdge 1 = q11EdgeS000G015082P01U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 32 - (12 : Int) * 5000706731023829605000) * (2500353365511914802500 : Int) = (5078314412433142345727 : Int) * 5000706731023829605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G015082X - pinnedEdge 1) = N3.frac (5078314412433142345727) (2500353365511914802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082P01U = N3.frac (5078314412433142345727) (2500353365511914802500) := rfl
  have hInt9 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5078314412433142345727 : Int) * 2500353365511914802500 = (5078314412433142345727 : Int) * 2500353365511914802500 := rfl
  have hBridge12 : (q11EdgeS000G015082X - pinnedEdge 1) = q11EdgeS000G015082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082P01LogArgument_exact : q11EdgeS000G015082P01U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082P01LogArgument := by
  have hBridge1 : q11EdgeS000G015082P01U = N3.frac (5078314412433142345727) (2500353365511914802500) := rfl
  have hInt2 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5078314412433142345727 : Int) * (5078314412433142345727 : Int) * (6251766952426759023310427590018614006250000 : Int) = (25789277271526171777693433726709887995158529 : Int) * 2500353365511914802500 * 2500353365511914802500 := rfl
  have hBridge6 : (q11EdgeS000G015082P01U * q11EdgeS000G015082P01U) = N3.frac (25789277271526171777693433726709887995158529) (6251766952426759023310427590018614006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01U ^ 2) = (q11EdgeS000G015082P01U * q11EdgeS000G015082P01U) := pow_two q11EdgeS000G015082P01U
  have hBridge8 : (q11EdgeS000G015082P01U ^ 2) = N3.frac (25789277271526171777693433726709887995158529) (6251766952426759023310427590018614006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt10 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27225606190000000 : Int) * (27225606190000000 : Int) * (1000282712388281443729668414402978241 : Int) = (741233632412966316100000000000000 : Int) * 1000141346204765921 * 1000141346204765921 := rfl
  have hBridge14 : (q11EdgeS000G015082Y * q11EdgeS000G015082Y) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G015082Y ^ 2) = (q11EdgeS000G015082Y * q11EdgeS000G015082Y) := pow_two q11EdgeS000G015082Y
  have hBridge16 : (q11EdgeS000G015082Y ^ 2) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := hBridge15.trans hBridge14
  have hInt17 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25789277271526171777693433726709887995158529 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 6251766952426759023310427590018614006250000) * (6251766952426759023310427590018614006250000 : Int) = (25793909981728752817169058726709887995158529 : Int) * 6251766952426759023310427590018614006250000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082P01U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (25793909981728752817169058726709887995158529) (6251766952426759023310427590018614006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082P01LogArgument = N3.frac (25793909981728752817169058726709887995158529) (6251766952426759023310427590018614006250000) := rfl
  have hInt23 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25793909981728752817169058726709887995158529 : Int) * 6251766952426759023310427590018614006250000 = (25793909981728752817169058726709887995158529 : Int) * 6251766952426759023310427590018614006250000 := rfl
  have hBridge26 : ((q11EdgeS000G015082P01U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082P01AtanArgument_exact : q11EdgeS000G015082P01U / q11EdgeS000G015082Y = q11EdgeS000G015082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G015082P01U = N3.frac (5078314412433142345727) (2500353365511914802500) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68064015475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5078314412433142345727 : Int) * 1000141346204765921 * (68064015475000000000 : Int) = (5078314412433142345727 : Int) * 2500353365511914802500 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082P01U / q11EdgeS000G015082Y) = N3.frac (5078314412433142345727) (68064015475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082P01AtanArgument = N3.frac (5078314412433142345727) (68064015475000000000) := rfl
  have hInt10 : (68064015475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68064015475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5078314412433142345727 : Int) * 68064015475000000000 = (5078314412433142345727 : Int) * 68064015475000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082P01U / q11EdgeS000G015082Y) = q11EdgeS000G015082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082P01LogK : Int := 2
def q11EdgeS000G015082P01LogDown : Rat := ((1134107531779 : Rat) / 1099511627776)
def q11EdgeS000G015082P01LogUp : Rat := ((283526882945 : Rat) / 274877906944)
def q11EdgeS000G015082P01LogY : Rat := ((34595904003 : Rat) / 2233619159555)
theorem q11EdgeS000G015082P01LogK_exact : logRed q11EdgeS000G015082P01LogArgument = q11EdgeS000G015082P01LogK := by
  have hBridge1 : q11EdgeS000G015082P01LogArgument = N3.frac (25793909981728752817169058726709887995158529) (6251766952426759023310427590018614006250000) := rfl
  have hInt2 : (6251766952426759023310427590018614006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1183951733653547208049168753132334855756431 : Int) * 25793909981728752817169058726709887995158529 + (4884818111896672133111247210807093579559689 : Int) * 6251766952426759023310427590018614006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082P01LogArgument.num = (25793909981728752817169058726709887995158529 : Int) ∧ q11EdgeS000G015082P01LogArgument.den = (6251766952426759023310427590018614006250000 : Nat) := N3.canonical hInt2 (-1183951733653547208049168753132334855756431) (4884818111896672133111247210807093579559689) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25793909981728752817169058726709887995158529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25793909981728752817169058726709887995158529 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25793909981728752817169058726709887995158529 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6251766952426759023310427590018614006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6251766952426759023310427590018614006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6251766952426759023310427590018614006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25793909981728752817169058726709887995158529 : Int) * 1 * (25007067809707036093241710360074456025000000 : Int) = (25793909981728752817169058726709887995158529 : Int) * 6251766952426759023310427590018614006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082P01LogArgument / pow2z (2 : Int)) = N3.frac (25793909981728752817169058726709887995158529) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25793909981728752817169058726709887995158529 : Int) * 3 ≤ (4 : Int) * 25007067809707036093241710360074456025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22646541293641885921459665260168160114524413 rfl
  have hBridge42 : (q11EdgeS000G015082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt45 : (2 : Int) * 25007067809707036093241710360074456025000000 ≤ (25793909981728752817169058726709887995158529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27367594325772186265023755459980751935475587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G015082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G015082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25793909981728752817169058726709887995158529 : Int) - (Nat.log2 6251766952426759023310427590018614006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G015082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G015082P01LogDown_exact : rdn (q11EdgeS000G015082P01LogArgument / pow2z q11EdgeS000G015082P01LogK) = q11EdgeS000G015082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G015082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P01LogArgument = N3.frac (25793909981728752817169058726709887995158529) (6251766952426759023310427590018614006250000) := rfl
  have hInt10 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25793909981728752817169058726709887995158529 : Int) * 1 * (25007067809707036093241710360074456025000000 : Int) = (25793909981728752817169058726709887995158529 : Int) * 6251766952426759023310427590018614006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P01LogArgument / pow2z q11EdgeS000G015082P01LogK) = N3.frac (25793909981728752817169058726709887995158529) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25007067809707036093241710360074456025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134107531779 : Int) * 25007067809707036093241710360074456025000000 ≤ (25793909981728752817169058726709887995158529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21265067711874441470072209292569909484701504 rfl
  have hInt18 : (25793909981728752817169058726709887995158529 : Int) * 1099511627776 < ((1134107531779 : Int)+1) * 25007067809707036093241710360074456025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3742000097832594623169501067504546540298495 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082P01LogArgument / pow2z q11EdgeS000G015082P01LogK)) = N3.frac (1134107531779) 1099511627776 := root129_rdn_cert (1134107531779 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P01LogDown = N3.frac (1134107531779) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134107531779 : Int) * 1099511627776 = (1134107531779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082P01LogArgument / pow2z q11EdgeS000G015082P01LogK)) = q11EdgeS000G015082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P01LogUp_exact : rup (q11EdgeS000G015082P01LogArgument / pow2z q11EdgeS000G015082P01LogK) = q11EdgeS000G015082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G015082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P01LogArgument = N3.frac (25793909981728752817169058726709887995158529) (6251766952426759023310427590018614006250000) := rfl
  have hInt10 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25793909981728752817169058726709887995158529 : Int) * 1 * (25007067809707036093241710360074456025000000 : Int) = (25793909981728752817169058726709887995158529 : Int) * 6251766952426759023310427590018614006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P01LogArgument / pow2z q11EdgeS000G015082P01LogK) = N3.frac (25793909981728752817169058726709887995158529) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25007067809707036093241710360074456025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134107531780 : Int)-1) * 25007067809707036093241710360074456025000000 < (25793909981728752817169058726709887995158529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21265067711874441470072209292569909484701503 rfl
  have hInt18 : (25793909981728752817169058726709887995158529 : Int) * 1099511627776 ≤ (1134107531780 : Int) * 25007067809707036093241710360074456025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3742000097832594623169501067504546540298496 rfl
  have hBridge19 : (rup (q11EdgeS000G015082P01LogArgument / pow2z q11EdgeS000G015082P01LogK)) = N3.frac (1134107531780) 1099511627776 := root129_rup_cert (1134107531780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P01LogUp = N3.frac (283526882945) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134107531780 : Int) * 274877906944 = (283526882945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082P01LogArgument / pow2z q11EdgeS000G015082P01LogK)) = q11EdgeS000G015082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P01LogY_exact : logCoordinate q11EdgeS000G015082P01LogDown = q11EdgeS000G015082P01LogY := by
  have hBridge1 : q11EdgeS000G015082P01LogDown = N3.frac (1134107531779) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1134107531779 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34595904003 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082P01LogDown - (1 : Rat)) = N3.frac (34595904003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1134107531779 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233619159555 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082P01LogDown + (1 : Rat)) = N3.frac (2233619159555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34595904003 : Int) * 1099511627776 * (2233619159555 : Int) = (34595904003 : Int) * 1099511627776 * (2233619159555 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082P01LogDown - (1 : Rat)) / (q11EdgeS000G015082P01LogDown + (1 : Rat))) = N3.frac (34595904003) (2233619159555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082P01LogDown = ((q11EdgeS000G015082P01LogDown - (1 : Rat)) / (q11EdgeS000G015082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082P01LogDown = N3.frac (34595904003) (2233619159555) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt23 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34595904003 : Int) * 2233619159555 = (34595904003 : Int) * 2233619159555 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082P01LogDown = q11EdgeS000G015082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082P01LogH0 : Rat := ((34003113136336965661087146521691645928722672504767543524672050601956189435838631511960241563181859477320553126296244754111524 : Rat) / 34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875)
def q11EdgeS000G015082P01LogH1 : Rat := ((6815978531850460445269211477436439943351324580429633260194970141438235999363375953278625156439991883 : Rat) / 20444992233124738332858187238743953575719950065780170676031778443592840394727443696880500928387890625)
def q11EdgeS000G015082P01LogH2 : Rat := ((273244774599293766906704132557050580954008984330441672050467139514402044704 : Rat) / 1365989756743706209245526566747480991801893872769501318302304536073633921875)
def q11EdgeS000G015082P01LogH3 : Rat := ((39121202284425591768250529161267786411147885368481 : Rat) / 273797318324079598511843531590881885364638132906875)
def q11EdgeS000G015082P01LogH4 : Rat := ((54890371938407093148594356 : Rat) / 493916400443187270232004475)
def q11EdgeS000G015082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P01LogP1 : Rat := ((1196876573784791424009 : Rat) / 4989054549931184547798025)
def q11EdgeS000G015082P01LogP2 : Rat := ((1432513532874821269791261261512074021632081 : Rat) / 24890665302189054410167593780989262305876193900625)
def q11EdgeS000G015082P01LogP3 : Rat := ((1714541889127563254752267623887073452739551290122069318268032729 : Rat) / 124180886976700564476866051522498271981990352069954665300209503279421265625)
def q11EdgeS000G015082P01LogP4 : Rat := ((2052095021869501638880121399006068358186394808462083896487681183858734959934928390561 : Rat) / 619545219185598131298732946628604653809695456538793050788841771017964860446286172632742452375390625)
def q11EdgeS000G015082P01LogP5 : Rat := ((2456104458855995749175469446410238455518634377630587828849506216461620284769100949795699241058809704379049 : Rat) / 3090944894666021367009612363671658370921835059282662581769175487768319889287500991482387653621890054106294613645542978515625)
def q11EdgeS000G015082P01LogP6 : Rat := ((2939653889573113408556154701748760809213318002242207698424638010659327828235138421661904385930010275450763088933259187815187441 : Rat) / 15420892690320079860818698212199747872740548889326534553949331159572457143694376456080801619847962884860890278340877920622628889900712433476806640625)
theorem q11EdgeS000G015082P01LogH6_exact : hsum (q11EdgeS000G015082P01LogY ^ 2) 6 0 = q11EdgeS000G015082P01LogH6 := by
  have hBridge1 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt2 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge6 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge8 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082P01LogH5_exact : hsum (q11EdgeS000G015082P01LogY ^ 2) 5 1 = q11EdgeS000G015082P01LogH5 := by
  have hBridge1 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt2 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge6 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge8 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1196876573784791424009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4989054549931184547798025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH6)) = q11EdgeS000G015082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P01LogY ^ 2) 5 0 q11EdgeS000G015082P01LogH6 q11EdgeS000G015082P01LogH5 q11EdgeS000G015082P01LogH6_exact hBridge32
theorem q11EdgeS000G015082P01LogH4_exact : hsum (q11EdgeS000G015082P01LogY ^ 2) 4 2 = q11EdgeS000G015082P01LogH4 := by
  have hBridge1 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt2 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge6 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge8 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P01LogH4 = N3.frac (54890371938407093148594356) (493916400443187270232004475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54879600049243030025778275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1196876573784791424009 : Int) * (1 : Int) * (54879600049243030025778275 : Int) = (1196876573784791424009 : Int) * 4989054549931184547798025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH5) = N3.frac (1196876573784791424009) (54879600049243030025778275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54879600049243030025778275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493916400443187270232004475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54879600049243030025778275 + (1196876573784791424009 : Int) * 9) * (493916400443187270232004475 : Int) = (54890371938407093148594356 : Int) * 9 * 54879600049243030025778275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH5)) = N3.frac (54890371938407093148594356) (493916400443187270232004475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493916400443187270232004475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493916400443187270232004475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54890371938407093148594356 : Int) * 493916400443187270232004475 = (54890371938407093148594356 : Int) * 493916400443187270232004475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH5)) = q11EdgeS000G015082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P01LogY ^ 2) 4 1 q11EdgeS000G015082P01LogH5 q11EdgeS000G015082P01LogH4 q11EdgeS000G015082P01LogH5_exact hBridge32
theorem q11EdgeS000G015082P01LogH3_exact : hsum (q11EdgeS000G015082P01LogY ^ 2) 3 3 = q11EdgeS000G015082P01LogH3 := by
  have hBridge1 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt2 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge6 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge8 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P01LogH3 = N3.frac (39121202284425591768250529161267786411147885368481) (273797318324079598511843531590881885364638132906875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P01LogH4 = N3.frac (54890371938407093148594356) (493916400443187270232004475) := rfl
  have hInt19 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493916400443187270232004475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273797318324079598511843531590881885364638132906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1196876573784791424009 : Int) * (54890371938407093148594356 : Int) * (273797318324079598511843531590881885364638132906875 : Int) = (7299666699934837987167505427517073342437810356 : Int) * 4989054549931184547798025 * 493916400443187270232004475 := rfl
  have hBridge23 : ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH4) = N3.frac (7299666699934837987167505427517073342437810356) (273797318324079598511843531590881885364638132906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273797318324079598511843531590881885364638132906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (273797318324079598511843531590881885364638132906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273797318324079598511843531590881885364638132906875 + (7299666699934837987167505427517073342437810356 : Int) * 7) * (273797318324079598511843531590881885364638132906875 : Int) = (39121202284425591768250529161267786411147885368481 : Int) * 7 * 273797318324079598511843531590881885364638132906875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH4)) = N3.frac (39121202284425591768250529161267786411147885368481) (273797318324079598511843531590881885364638132906875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (273797318324079598511843531590881885364638132906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (273797318324079598511843531590881885364638132906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39121202284425591768250529161267786411147885368481 : Int) * 273797318324079598511843531590881885364638132906875 = (39121202284425591768250529161267786411147885368481 : Int) * 273797318324079598511843531590881885364638132906875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH4)) = q11EdgeS000G015082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P01LogY ^ 2) 3 2 q11EdgeS000G015082P01LogH4 q11EdgeS000G015082P01LogH3 q11EdgeS000G015082P01LogH4_exact hBridge32
theorem q11EdgeS000G015082P01LogH2_exact : hsum (q11EdgeS000G015082P01LogY ^ 2) 2 4 = q11EdgeS000G015082P01LogH2 := by
  have hBridge1 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt2 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge6 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge8 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P01LogH2 = N3.frac (273244774599293766906704132557050580954008984330441672050467139514402044704) (1365989756743706209245526566747480991801893872769501318302304536073633921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P01LogH3 = N3.frac (39121202284425591768250529161267786411147885368481) (273797318324079598511843531590881885364638132906875) := rfl
  have hInt19 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (273797318324079598511843531590881885364638132906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1365989756743706209245526566747480991801893872769501318302304536073633921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1196876573784791424009 : Int) * (39121202284425591768250529161267786411147885368481 : Int) * (1365989756743706209245526566747480991801893872769501318302304536073633921875 : Int) = (46823250552525057598819207554382593630209776541408390006232299675260329 : Int) * 4989054549931184547798025 * 273797318324079598511843531590881885364638132906875 := rfl
  have hBridge23 : ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH3) = N3.frac (46823250552525057598819207554382593630209776541408390006232299675260329) (1365989756743706209245526566747480991801893872769501318302304536073633921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1365989756743706209245526566747480991801893872769501318302304536073633921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1365989756743706209245526566747480991801893872769501318302304536073633921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1365989756743706209245526566747480991801893872769501318302304536073633921875 + (46823250552525057598819207554382593630209776541408390006232299675260329 : Int) * 5) * (1365989756743706209245526566747480991801893872769501318302304536073633921875 : Int) = (273244774599293766906704132557050580954008984330441672050467139514402044704 : Int) * 5 * 1365989756743706209245526566747480991801893872769501318302304536073633921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH3)) = N3.frac (273244774599293766906704132557050580954008984330441672050467139514402044704) (1365989756743706209245526566747480991801893872769501318302304536073633921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1365989756743706209245526566747480991801893872769501318302304536073633921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1365989756743706209245526566747480991801893872769501318302304536073633921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273244774599293766906704132557050580954008984330441672050467139514402044704 : Int) * 1365989756743706209245526566747480991801893872769501318302304536073633921875 = (273244774599293766906704132557050580954008984330441672050467139514402044704 : Int) * 1365989756743706209245526566747480991801893872769501318302304536073633921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH3)) = q11EdgeS000G015082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P01LogY ^ 2) 2 3 q11EdgeS000G015082P01LogH3 q11EdgeS000G015082P01LogH2 q11EdgeS000G015082P01LogH3_exact hBridge32
theorem q11EdgeS000G015082P01LogH1_exact : hsum (q11EdgeS000G015082P01LogY ^ 2) 1 5 = q11EdgeS000G015082P01LogH1 := by
  have hBridge1 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt2 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge6 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge8 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P01LogH1 = N3.frac (6815978531850460445269211477436439943351324580429633260194970141438235999363375953278625156439991883) (20444992233124738332858187238743953575719950065780170676031778443592840394727443696880500928387890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P01LogH2 = N3.frac (273244774599293766906704132557050580954008984330441672050467139514402044704) (1365989756743706209245526566747480991801893872769501318302304536073633921875) := rfl
  have hInt19 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1365989756743706209245526566747480991801893872769501318302304536073633921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6814997411041579444286062412914651191906650021926723558677259481197613464909147898960166976129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1196876573784791424009 : Int) * (273244774599293766906704132557050580954008984330441672050467139514402044704 : Int) * (6814997411041579444286062412914651191906650021926723558677259481197613464909147898960166976129296875 : Int) = (327040269627000327716354840596250481558186167636567172570220080207511484742684772819393436898336 : Int) * 4989054549931184547798025 * 1365989756743706209245526566747480991801893872769501318302304536073633921875 := rfl
  have hBridge23 : ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH2) = N3.frac (327040269627000327716354840596250481558186167636567172570220080207511484742684772819393436898336) (6814997411041579444286062412914651191906650021926723558677259481197613464909147898960166976129296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6814997411041579444286062412914651191906650021926723558677259481197613464909147898960166976129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20444992233124738332858187238743953575719950065780170676031778443592840394727443696880500928387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6814997411041579444286062412914651191906650021926723558677259481197613464909147898960166976129296875 + (327040269627000327716354840596250481558186167636567172570220080207511484742684772819393436898336 : Int) * 3) * (20444992233124738332858187238743953575719950065780170676031778443592840394727443696880500928387890625 : Int) = (6815978531850460445269211477436439943351324580429633260194970141438235999363375953278625156439991883 : Int) * 3 * 6814997411041579444286062412914651191906650021926723558677259481197613464909147898960166976129296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH2)) = N3.frac (6815978531850460445269211477436439943351324580429633260194970141438235999363375953278625156439991883) (20444992233124738332858187238743953575719950065780170676031778443592840394727443696880500928387890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20444992233124738332858187238743953575719950065780170676031778443592840394727443696880500928387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20444992233124738332858187238743953575719950065780170676031778443592840394727443696880500928387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6815978531850460445269211477436439943351324580429633260194970141438235999363375953278625156439991883 : Int) * 20444992233124738332858187238743953575719950065780170676031778443592840394727443696880500928387890625 = (6815978531850460445269211477436439943351324580429633260194970141438235999363375953278625156439991883 : Int) * 20444992233124738332858187238743953575719950065780170676031778443592840394727443696880500928387890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH2)) = q11EdgeS000G015082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P01LogY ^ 2) 1 4 q11EdgeS000G015082P01LogH2 q11EdgeS000G015082P01LogH1 q11EdgeS000G015082P01LogH2_exact hBridge32
theorem q11EdgeS000G015082P01LogH0_exact : hsum (q11EdgeS000G015082P01LogY ^ 2) 0 6 = q11EdgeS000G015082P01LogH0 := by
  have hBridge1 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt2 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge6 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge8 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P01LogH0 = N3.frac (34003113136336965661087146521691645928722672504767543524672050601956189435838631511960241563181859477320553126296244754111524) (34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P01LogH1 = N3.frac (6815978531850460445269211477436439943351324580429633260194970141438235999363375953278625156439991883) (20444992233124738332858187238743953575719950065780170676031778443592840394727443696880500928387890625) := rfl
  have hInt19 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20444992233124738332858187238743953575719950065780170676031778443592840394727443696880500928387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1196876573784791424009 : Int) * (6815978531850460445269211477436439943351324580429633260194970141438235999363375953278625156439991883 : Int) * (34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 : Int) = (2719295010730623981410521303403848582486852658255125211120236504670653676120605653977373341068882151312376195271990439649 : Int) * 4989054549931184547798025 * 20444992233124738332858187238743953575719950065780170676031778443592840394727443696880500928387890625 := rfl
  have hBridge23 : ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH1) = N3.frac (2719295010730623981410521303403848582486852658255125211120236504670653676120605653977373341068882151312376195271990439649) (34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 + (2719295010730623981410521303403848582486852658255125211120236504670653676120605653977373341068882151312376195271990439649 : Int) * 1) * (34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 : Int) = (34003113136336965661087146521691645928722672504767543524672050601956189435838631511960241563181859477320553126296244754111524 : Int) * 1 * 34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH1)) = N3.frac (34003113136336965661087146521691645928722672504767543524672050601956189435838631511960241563181859477320553126296244754111524) (34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34003113136336965661087146521691645928722672504767543524672050601956189435838631511960241563181859477320553126296244754111524 : Int) * 34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 = (34003113136336965661087146521691645928722672504767543524672050601956189435838631511960241563181859477320553126296244754111524 : Int) * 34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P01LogY ^ 2) * q11EdgeS000G015082P01LogH1)) = q11EdgeS000G015082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P01LogY ^ 2) 0 5 q11EdgeS000G015082P01LogH1 q11EdgeS000G015082P01LogH0 q11EdgeS000G015082P01LogH1_exact hBridge32
theorem q11EdgeS000G015082P01LogP0_exact : (q11EdgeS000G015082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P01LogP0 := by
  have hBridge1 : q11EdgeS000G015082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082P01LogP1_exact : (q11EdgeS000G015082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P01LogP1 := by
  have hBridge1 : q11EdgeS000G015082P01LogP1 = N3.frac (1196876573784791424009) (4989054549931184547798025) := rfl
  have hBridge2 : q11EdgeS000G015082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt4 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge8 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge10 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1196876573784791424009 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 1 * 4989054549931184547798025 := rfl
  have hBridge15 : (q11EdgeS000G015082P01LogP0 * (q11EdgeS000G015082P01LogY ^ 2)) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1196876573784791424009 : Int) * 4989054549931184547798025 = (1196876573784791424009 : Int) * 4989054549931184547798025 := rfl
  have hBridge19 : (q11EdgeS000G015082P01LogP0 * (q11EdgeS000G015082P01LogY ^ 2)) = q11EdgeS000G015082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P01LogY ^ 2) 0 q11EdgeS000G015082P01LogP0 q11EdgeS000G015082P01LogP1 q11EdgeS000G015082P01LogP0_exact hBridge19
theorem q11EdgeS000G015082P01LogP2_exact : (q11EdgeS000G015082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P01LogP2 := by
  have hBridge1 : q11EdgeS000G015082P01LogP2 = N3.frac (1432513532874821269791261261512074021632081) (24890665302189054410167593780989262305876193900625) := rfl
  have hBridge2 : q11EdgeS000G015082P01LogP1 = N3.frac (1196876573784791424009) (4989054549931184547798025) := rfl
  have hBridge3 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt4 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge8 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge10 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge9.trans hBridge8
  have hInt11 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24890665302189054410167593780989262305876193900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1196876573784791424009 : Int) * (1196876573784791424009 : Int) * (24890665302189054410167593780989262305876193900625 : Int) = (1432513532874821269791261261512074021632081 : Int) * 4989054549931184547798025 * 4989054549931184547798025 := rfl
  have hBridge15 : (q11EdgeS000G015082P01LogP1 * (q11EdgeS000G015082P01LogY ^ 2)) = N3.frac (1432513532874821269791261261512074021632081) (24890665302189054410167593780989262305876193900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24890665302189054410167593780989262305876193900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24890665302189054410167593780989262305876193900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1432513532874821269791261261512074021632081 : Int) * 24890665302189054410167593780989262305876193900625 = (1432513532874821269791261261512074021632081 : Int) * 24890665302189054410167593780989262305876193900625 := rfl
  have hBridge19 : (q11EdgeS000G015082P01LogP1 * (q11EdgeS000G015082P01LogY ^ 2)) = q11EdgeS000G015082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P01LogY ^ 2) 1 q11EdgeS000G015082P01LogP1 q11EdgeS000G015082P01LogP2 q11EdgeS000G015082P01LogP1_exact hBridge19
theorem q11EdgeS000G015082P01LogP3_exact : (q11EdgeS000G015082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P01LogP3 := by
  have hBridge1 : q11EdgeS000G015082P01LogP3 = N3.frac (1714541889127563254752267623887073452739551290122069318268032729) (124180886976700564476866051522498271981990352069954665300209503279421265625) := rfl
  have hBridge2 : q11EdgeS000G015082P01LogP2 = N3.frac (1432513532874821269791261261512074021632081) (24890665302189054410167593780989262305876193900625) := rfl
  have hBridge3 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt4 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge8 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge10 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge9.trans hBridge8
  have hInt11 : (24890665302189054410167593780989262305876193900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124180886976700564476866051522498271981990352069954665300209503279421265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1432513532874821269791261261512074021632081 : Int) * (1196876573784791424009 : Int) * (124180886976700564476866051522498271981990352069954665300209503279421265625 : Int) = (1714541889127563254752267623887073452739551290122069318268032729 : Int) * 24890665302189054410167593780989262305876193900625 * 4989054549931184547798025 := rfl
  have hBridge15 : (q11EdgeS000G015082P01LogP2 * (q11EdgeS000G015082P01LogY ^ 2)) = N3.frac (1714541889127563254752267623887073452739551290122069318268032729) (124180886976700564476866051522498271981990352069954665300209503279421265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124180886976700564476866051522498271981990352069954665300209503279421265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124180886976700564476866051522498271981990352069954665300209503279421265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1714541889127563254752267623887073452739551290122069318268032729 : Int) * 124180886976700564476866051522498271981990352069954665300209503279421265625 = (1714541889127563254752267623887073452739551290122069318268032729 : Int) * 124180886976700564476866051522498271981990352069954665300209503279421265625 := rfl
  have hBridge19 : (q11EdgeS000G015082P01LogP2 * (q11EdgeS000G015082P01LogY ^ 2)) = q11EdgeS000G015082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P01LogY ^ 2) 2 q11EdgeS000G015082P01LogP2 q11EdgeS000G015082P01LogP3 q11EdgeS000G015082P01LogP2_exact hBridge19
theorem q11EdgeS000G015082P01LogP4_exact : (q11EdgeS000G015082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P01LogP4 := by
  have hBridge1 : q11EdgeS000G015082P01LogP4 = N3.frac (2052095021869501638880121399006068358186394808462083896487681183858734959934928390561) (619545219185598131298732946628604653809695456538793050788841771017964860446286172632742452375390625) := rfl
  have hBridge2 : q11EdgeS000G015082P01LogP3 = N3.frac (1714541889127563254752267623887073452739551290122069318268032729) (124180886976700564476866051522498271981990352069954665300209503279421265625) := rfl
  have hBridge3 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt4 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge8 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge10 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge9.trans hBridge8
  have hInt11 : (124180886976700564476866051522498271981990352069954665300209503279421265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619545219185598131298732946628604653809695456538793050788841771017964860446286172632742452375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1714541889127563254752267623887073452739551290122069318268032729 : Int) * (1196876573784791424009 : Int) * (619545219185598131298732946628604653809695456538793050788841771017964860446286172632742452375390625 : Int) = (2052095021869501638880121399006068358186394808462083896487681183858734959934928390561 : Int) * 124180886976700564476866051522498271981990352069954665300209503279421265625 * 4989054549931184547798025 := rfl
  have hBridge15 : (q11EdgeS000G015082P01LogP3 * (q11EdgeS000G015082P01LogY ^ 2)) = N3.frac (2052095021869501638880121399006068358186394808462083896487681183858734959934928390561) (619545219185598131298732946628604653809695456538793050788841771017964860446286172632742452375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619545219185598131298732946628604653809695456538793050788841771017964860446286172632742452375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619545219185598131298732946628604653809695456538793050788841771017964860446286172632742452375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2052095021869501638880121399006068358186394808462083896487681183858734959934928390561 : Int) * 619545219185598131298732946628604653809695456538793050788841771017964860446286172632742452375390625 = (2052095021869501638880121399006068358186394808462083896487681183858734959934928390561 : Int) * 619545219185598131298732946628604653809695456538793050788841771017964860446286172632742452375390625 := rfl
  have hBridge19 : (q11EdgeS000G015082P01LogP3 * (q11EdgeS000G015082P01LogY ^ 2)) = q11EdgeS000G015082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P01LogY ^ 2) 3 q11EdgeS000G015082P01LogP3 q11EdgeS000G015082P01LogP4 q11EdgeS000G015082P01LogP3_exact hBridge19
theorem q11EdgeS000G015082P01LogP5_exact : (q11EdgeS000G015082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P01LogP5 := by
  have hBridge1 : q11EdgeS000G015082P01LogP5 = N3.frac (2456104458855995749175469446410238455518634377630587828849506216461620284769100949795699241058809704379049) (3090944894666021367009612363671658370921835059282662581769175487768319889287500991482387653621890054106294613645542978515625) := rfl
  have hBridge2 : q11EdgeS000G015082P01LogP4 = N3.frac (2052095021869501638880121399006068358186394808462083896487681183858734959934928390561) (619545219185598131298732946628604653809695456538793050788841771017964860446286172632742452375390625) := rfl
  have hBridge3 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt4 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge8 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge10 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge9.trans hBridge8
  have hInt11 : (619545219185598131298732946628604653809695456538793050788841771017964860446286172632742452375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3090944894666021367009612363671658370921835059282662581769175487768319889287500991482387653621890054106294613645542978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2052095021869501638880121399006068358186394808462083896487681183858734959934928390561 : Int) * (1196876573784791424009 : Int) * (3090944894666021367009612363671658370921835059282662581769175487768319889287500991482387653621890054106294613645542978515625 : Int) = (2456104458855995749175469446410238455518634377630587828849506216461620284769100949795699241058809704379049 : Int) * 619545219185598131298732946628604653809695456538793050788841771017964860446286172632742452375390625 * 4989054549931184547798025 := rfl
  have hBridge15 : (q11EdgeS000G015082P01LogP4 * (q11EdgeS000G015082P01LogY ^ 2)) = N3.frac (2456104458855995749175469446410238455518634377630587828849506216461620284769100949795699241058809704379049) (3090944894666021367009612363671658370921835059282662581769175487768319889287500991482387653621890054106294613645542978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3090944894666021367009612363671658370921835059282662581769175487768319889287500991482387653621890054106294613645542978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3090944894666021367009612363671658370921835059282662581769175487768319889287500991482387653621890054106294613645542978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2456104458855995749175469446410238455518634377630587828849506216461620284769100949795699241058809704379049 : Int) * 3090944894666021367009612363671658370921835059282662581769175487768319889287500991482387653621890054106294613645542978515625 = (2456104458855995749175469446410238455518634377630587828849506216461620284769100949795699241058809704379049 : Int) * 3090944894666021367009612363671658370921835059282662581769175487768319889287500991482387653621890054106294613645542978515625 := rfl
  have hBridge19 : (q11EdgeS000G015082P01LogP4 * (q11EdgeS000G015082P01LogY ^ 2)) = q11EdgeS000G015082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P01LogY ^ 2) 4 q11EdgeS000G015082P01LogP4 q11EdgeS000G015082P01LogP5 q11EdgeS000G015082P01LogP4_exact hBridge19
theorem q11EdgeS000G015082P01LogP6_exact : (q11EdgeS000G015082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P01LogP6 := by
  have hBridge1 : q11EdgeS000G015082P01LogP6 = N3.frac (2939653889573113408556154701748760809213318002242207698424638010659327828235138421661904385930010275450763088933259187815187441) (15420892690320079860818698212199747872740548889326534553949331159572457143694376456080801619847962884860890278340877920622628889900712433476806640625) := rfl
  have hBridge2 : q11EdgeS000G015082P01LogP5 = N3.frac (2456104458855995749175469446410238455518634377630587828849506216461620284769100949795699241058809704379049) (3090944894666021367009612363671658370921835059282662581769175487768319889287500991482387653621890054106294613645542978515625) := rfl
  have hBridge3 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hInt4 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge8 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge10 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge9.trans hBridge8
  have hInt11 : (3090944894666021367009612363671658370921835059282662581769175487768319889287500991482387653621890054106294613645542978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15420892690320079860818698212199747872740548889326534553949331159572457143694376456080801619847962884860890278340877920622628889900712433476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2456104458855995749175469446410238455518634377630587828849506216461620284769100949795699241058809704379049 : Int) * (1196876573784791424009 : Int) * (15420892690320079860818698212199747872740548889326534553949331159572457143694376456080801619847962884860890278340877920622628889900712433476806640625 : Int) = (2939653889573113408556154701748760809213318002242207698424638010659327828235138421661904385930010275450763088933259187815187441 : Int) * 3090944894666021367009612363671658370921835059282662581769175487768319889287500991482387653621890054106294613645542978515625 * 4989054549931184547798025 := rfl
  have hBridge15 : (q11EdgeS000G015082P01LogP5 * (q11EdgeS000G015082P01LogY ^ 2)) = N3.frac (2939653889573113408556154701748760809213318002242207698424638010659327828235138421661904385930010275450763088933259187815187441) (15420892690320079860818698212199747872740548889326534553949331159572457143694376456080801619847962884860890278340877920622628889900712433476806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15420892690320079860818698212199747872740548889326534553949331159572457143694376456080801619847962884860890278340877920622628889900712433476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15420892690320079860818698212199747872740548889326534553949331159572457143694376456080801619847962884860890278340877920622628889900712433476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2939653889573113408556154701748760809213318002242207698424638010659327828235138421661904385930010275450763088933259187815187441 : Int) * 15420892690320079860818698212199747872740548889326534553949331159572457143694376456080801619847962884860890278340877920622628889900712433476806640625 = (2939653889573113408556154701748760809213318002242207698424638010659327828235138421661904385930010275450763088933259187815187441 : Int) * 15420892690320079860818698212199747872740548889326534553949331159572457143694376456080801619847962884860890278340877920622628889900712433476806640625 := rfl
  have hBridge19 : (q11EdgeS000G015082P01LogP5 * (q11EdgeS000G015082P01LogY ^ 2)) = q11EdgeS000G015082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P01LogY ^ 2) 5 q11EdgeS000G015082P01LogP5 q11EdgeS000G015082P01LogP6 q11EdgeS000G015082P01LogP5_exact hBridge19
def q11EdgeS000G015082P01LogPositive : QI := ⟨((194788693917 : Rat) / 137438953472), ((779154775669 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082P01LogPositive_exact : logPos q11EdgeS000G015082P01LogArgument q11EdgeS000G015082P01LogK = q11EdgeS000G015082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082P01LogArgument q11EdgeS000G015082P01LogK q11EdgeS000G015082P01LogDown q11EdgeS000G015082P01LogUp q11EdgeS000G015082P01LogY q11EdgeS000G015082P01LogH0 q11EdgeS000G015082P01LogP6 q11EdgeS000G015082P01LogPositive
    q11EdgeS000G015082P01LogDown_exact q11EdgeS000G015082P01LogUp_exact q11EdgeS000G015082P01LogY_exact q11EdgeS000G015082P01LogH0_exact q11EdgeS000G015082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P01LogDown = N3.frac (1134107531779) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082P01LogUp = N3.frac (283526882945) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G015082P01LogY = N3.frac (34595904003) (2233619159555) := rfl
  have hBridge7 : q11EdgeS000G015082P01LogH0 = N3.frac (34003113136336965661087146521691645928722672504767543524672050601956189435838631511960241563181859477320553126296244754111524) (34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875) := rfl
  have hBridge8 : q11EdgeS000G015082P01LogP6 = N3.frac (2939653889573113408556154701748760809213318002242207698424638010659327828235138421661904385930010275450763088933259187815187441) (15420892690320079860818698212199747872740548889326534553949331159572457143694376456080801619847962884860890278340877920622628889900712433476806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1134107531779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134107531778 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233619159555 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233619159554 rfl
  have hInt15 : (0 : Int) * 2233619159555 ≤ (34595904003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34595904003 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G015082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34595904003 : Int) * (34003113136336965661087146521691645928722672504767543524672050601956189435838631511960241563181859477320553126296244754111524 : Int) * (75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625 : Int) = (1176368437867861915071278353681639539717155358384545495609678524682434693733956023586667263472530269708417611616206418452634623860030572 : Int) * 2233619159555 * 34000393841326235037105736000388242080140185652109288399460930365451518782162510906306264189840790595169240750100972763671875 := rfl
  have hBridge21 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogH0) = N3.frac (1176368437867861915071278353681639539717155358384545495609678524682434693733956023586667263472530269708417611616206418452634623860030572) (75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1176368437867861915071278353681639539717155358384545495609678524682434693733956023586667263472530269708417611616206418452634623860030572 : Int) * (75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625 : Int) = (2352736875735723830142556707363279079434310716769090991219357049364869387467912047173334526945060539416835223232412836905269247720061144 : Int) * 1 * 75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogH0)) = N3.frac (2352736875735723830142556707363279079434310716769090991219357049364869387467912047173334526945060539416835223232412836905269247720061144) (75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15420892690320079860818698212199747872740548889326534553949331159572457143694376456080801619847962884860890278340877920622628889900712433476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34444401370540579662662342074962781891293643904746922820352971870698605318424889007610979483295489465761814976596821760861972343374691933058203695218055419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34595904003 : Int) * (2939653889573113408556154701748760809213318002242207698424638010659327828235138421661904385930010275450763088933259187815187441 : Int) * (34444401370540579662662342074962781891293643904746922820352971870698605318424889007610979483295489465761814976596821760861972343374691933058203695218055419921875 : Int) = (101699983765716994132240846896517225179752547554683156289486350946794996282129321747232179857799299366298187377830786535571972014287226323 : Int) * 2233619159555 * 15420892690320079860818698212199747872740548889326534553949331159572457143694376456080801619847962884860890278340877920622628889900712433476806640625 := rfl
  have hBridge31 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogP6) = N3.frac (101699983765716994132240846896517225179752547554683156289486350946794996282129321747232179857799299366298187377830786535571972014287226323) (34444401370540579662662342074962781891293643904746922820352971870698605318424889007610979483295489465761814976596821760861972343374691933058203695218055419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233619159555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34595904003 : Int) * (34595904003 : Int) * (4989054549931184547798025 : Int) = (1196876573784791424009 : Int) * 2233619159555 * 2233619159555 := rfl
  have hBridge36 : (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) = N3.frac (1196876573784791424009) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G015082P01LogY ^ 2) = (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogY) := pow_two q11EdgeS000G015082P01LogY
  have hBridge38 : (q11EdgeS000G015082P01LogY ^ 2) = N3.frac (1196876573784791424009) (4989054549931184547798025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4989054549931184547798025 - (1196876573784791424009 : Int) * 1) * (4989054549931184547798025 : Int) = (4987857673357399756374016 : Int) * 1 * 4989054549931184547798025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G015082P01LogY ^ 2)) = N3.frac (4987857673357399756374016) (4989054549931184547798025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34444401370540579662662342074962781891293643904746922820352971870698605318424889007610979483295489465761814976596821760861972343374691933058203695218055419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4989054549931184547798025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34436138142170184430014151882350464755980210823309408358813860722998565577266236893200776671370984974559530200711583505138114815289039041900085195571200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4987857673357399756374016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (101699983765716994132240846896517225179752547554683156289486350946794996282129321747232179857799299366298187377830786535571972014287226323 : Int) * 4989054549931184547798025 * (34436138142170184430014151882350464755980210823309408358813860722998565577266236893200776671370984974559530200711583505138114815289039041900085195571200000000000 : Int) = (101699983765716994132240846896517225179752547554683156289486350946794996282129321747232179857799299366298187377830786535571972014287226323 : Int) * 34444401370540579662662342074962781891293643904746922820352971870698605318424889007610979483295489465761814976596821760861972343374691933058203695218055419921875 * (4987857673357399756374016 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogP6) / ((1 : Rat) - (q11EdgeS000G015082P01LogY ^ 2))) = N3.frac (101699983765716994132240846896517225179752547554683156289486350946794996282129321747232179857799299366298187377830786535571972014287226323) (34436138142170184430014151882350464755980210823309408358813860722998565577266236893200776671370984974559530200711583505138114815289039041900085195571200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34436138142170184430014151882350464755980210823309408358813860722998565577266236893200776671370984974559530200711583505138114815289039041900085195571200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17218069071085092215007075941175232377990105411654704179406930361499282788633118446600388335685492487279765100355791752569057407644519520950042597785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (101699983765716994132240846896517225179752547554683156289486350946794996282129321747232179857799299366298187377830786535571972014287226323 : Int) * (17218069071085092215007075941175232377990105411654704179406930361499282788633118446600388335685492487279765100355791752569057407644519520950042597785600000000000 : Int) = (101699983765716994132240846896517225179752547554683156289486350946794996282129321747232179857799299366298187377830786535571972014287226323 : Int) * 1 * 34436138142170184430014151882350464755980210823309408358813860722998565577266236893200776671370984974559530200711583505138114815289039041900085195571200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogP6) / ((1 : Rat) - (q11EdgeS000G015082P01LogY ^ 2)))) = N3.frac (101699983765716994132240846896517225179752547554683156289486350946794996282129321747232179857799299366298187377830786535571972014287226323) (17218069071085092215007075941175232377990105411654704179406930361499282788633118446600388335685492487279765100355791752569057407644519520950042597785600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G015082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G015082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G015082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G015082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((283526882945 : Int) * 1099511627776 - (1134107531779 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G015082P01LogUp - q11EdgeS000G015082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134107531779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1134107531779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1134107531779 : Int) = (1 : Int) * 1099511627776 * (1134107531779 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G015082P01LogUp - q11EdgeS000G015082P01LogDown) / q11EdgeS000G015082P01LogDown) = N3.frac (1) (1134107531779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17218069071085092215007075941175232377990105411654704179406930361499282788633118446600388335685492487279765100355791752569057407644519520950042597785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (189398759781936014365077835352927556157891159528201745973476233976492110674964302912604271692540417360077416103913709278259631484089714730450468575641600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2352736875735723830142556707363279079434310716769090991219357049364869387467912047173334526945060539416835223232412836905269247720061144 : Int) * 17218069071085092215007075941175232377990105411654704179406930361499282788633118446600388335685492487279765100355791752569057407644519520950042597785600000000000 - (101699983765716994132240846896517225179752547554683156289486350946794996282129321747232179857799299366298187377830786535571972014287226323 : Int) * 75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625) * (189398759781936014365077835352927556157891159528201745973476233976492110674964302912604271692540417360077416103913709278259631484089714730450468575641600000000000 : Int) = (5867558339514672606291687004854104538704145872641014173604926257200852604789024883144988651806473728886731677121137850030791576651418799841594960370816466927599 : Int) * 75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625 * 17218069071085092215007075941175232377990105411654704179406930361499282788633118446600388335685492487279765100355791752569057407644519520950042597785600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogP6) / ((1 : Rat) - (q11EdgeS000G015082P01LogY ^ 2))))) = N3.frac (5867558339514672606291687004854104538704145872641014173604926257200852604789024883144988651806473728886731677121137850030791576651418799841594960370816466927599) (189398759781936014365077835352927556157891159528201745973476233976492110674964302912604271692540417360077416103913709278259631484089714730450468575641600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G015082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (189398759781936014365077835352927556157891159528201745973476233976492110674964302912604271692540417360077416103913709278259631484089714730450468575641600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1849597263495468890283963235868433165604405854767595175522228847426680768310198270630901090747465013282006016639782317170504213711813620414555357184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5867558339514672606291687004854104538704145872641014173604926257200852604789024883144988651806473728886731677121137850030791576651418799841594960370816466927599 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 189398759781936014365077835352927556157891159528201745973476233976492110674964302912604271692540417360077416103913709278259631484089714730450468575641600000000000) * (1849597263495468890283963235868433165604405854767595175522228847426680768310198270630901090747465013282006016639782317170504213711813620414555357184000000000000000000000 : Int) = (2621386631135872006836547901733639802352921225387493882961361404162966851915169508247309121393932957339053704729332237069545219254784826854609572859362311377579501587831 : Int) * 189398759781936014365077835352927556157891159528201745973476233976492110674964302912604271692540417360077416103913709278259631484089714730450468575641600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogP6) / ((1 : Rat) - (q11EdgeS000G015082P01LogY ^ 2))))) + ((q11EdgeS000G015082P01LogK : Rat) * L2.lo)) = N3.frac (2621386631135872006836547901733639802352921225387493882961361404162966851915169508247309121393932957339053704729332237069545219254784826854609572859362311377579501587831) (1849597263495468890283963235868433165604405854767595175522228847426680768310198270630901090747465013282006016639782317170504213711813620414555357184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17218069071085092215007075941175232377990105411654704179406930361499282788633118446600388335685492487279765100355791752569057407644519520950042597785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (37879751956387202873015567070585511231578231905640349194695246795298422134992860582520854338508083472015483220782741855651926296817942946090093715128320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2352736875735723830142556707363279079434310716769090991219357049364869387467912047173334526945060539416835223232412836905269247720061144 : Int) * 17218069071085092215007075941175232377990105411654704179406930361499282788633118446600388335685492487279765100355791752569057407644519520950042597785600000000000 + (101699983765716994132240846896517225179752547554683156289486350946794996282129321747232179857799299366298187377830786535571972014287226323 : Int) * 75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625) * (37879751956387202873015567070585511231578231905640349194695246795298422134992860582520854338508083472015483220782741855651926296817942946090093715128320000000000 : Int) = (1173511667902934521258784880899390062515011034254547510511776162649411126845478716573163628344936114793034157015601886923370027354746215429075508751026157181341 : Int) * 75943931116402103130152508284856892428746606432846018367813034397938200390312124735972319169143979658438667767227992565780719073291015625 * 17218069071085092215007075941175232377990105411654704179406930361499282788633118446600388335685492487279765100355791752569057407644519520950042597785600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogP6) / ((1 : Rat) - (q11EdgeS000G015082P01LogY ^ 2))))) = N3.frac (1173511667902934521258784880899390062515011034254547510511776162649411126845478716573163628344936114793034157015601886923370027354746215429075508751026157181341) (37879751956387202873015567070585511231578231905640349194695246795298422134992860582520854338508083472015483220782741855651926296817942946090093715128320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (37879751956387202873015567070585511231578231905640349194695246795298422134992860582520854338508083472015483220782741855651926296817942946090093715128320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134107531779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (37879751956387202873015567070585511231578231905640349194695246795298422134992860582520854338508083472015483220782741855651926296817942946090093715128320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1173511667902934521258784880899390062515011034254547510511776162649411126845478716573163628344936114793034157015601886923370027354746215429075508751026157181341 : Int) * 1134107531779 + (1 : Int) * 37879751956387202873015567070585511231578231905640349194695246795298422134992860582520854338508083472015483220782741855651926296817942946090093715128320000000000) * (37879751956387202873015567070585511231578231905640349194695246795298422134992860582520854338508083472015483220782741855651926296817942946090093715128320000000000 : Int) = (1173511667936335015387386358237463586183575965328765155045541986044592928499921480912925293468599346341731478994306099759932312784071969502895498685106157181341 : Int) * 37879751956387202873015567070585511231578231905640349194695246795298422134992860582520854338508083472015483220782741855651926296817942946090093715128320000000000 * 1134107531779 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogP6) / ((1 : Rat) - (q11EdgeS000G015082P01LogY ^ 2))))) + ((q11EdgeS000G015082P01LogUp - q11EdgeS000G015082P01LogDown) / q11EdgeS000G015082P01LogDown)) = N3.frac (1173511667936335015387386358237463586183575965328765155045541986044592928499921480912925293468599346341731478994306099759932312784071969502895498685106157181341) (37879751956387202873015567070585511231578231905640349194695246795298422134992860582520854338508083472015483220782741855651926296817942946090093715128320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G015082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (37879751956387202873015567070585511231578231905640349194695246795298422134992860582520854338508083472015483220782741855651926296817942946090093715128320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1849597263495468890283963235868433165604405854767595175522228847426680768310198270630901090747465013282006016639782317170504213711813620414555357184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1173511667936335015387386358237463586183575965328765155045541986044592928499921480912925293468599346341731478994306099759932312784071969502895498685106157181341 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 37879751956387202873015567070585511231578231905640349194695246795298422134992860582520854338508083472015483220782741855651926296817942946090093715128320000000000) * (1849597263495468890283963235868433165604405854767595175522228847426680768310198270630901090747465013282006016639782317170504213711813620414555357184000000000000000000000 : Int) = (2621386631137502890342642064877166027166826397503789456339667712679358605134481373377901133472902211329748375249209907806742727257487643907631074773648383139688944333449 : Int) * 37879751956387202873015567070585511231578231905640349194695246795298422134992860582520854338508083472015483220782741855651926296817942946090093715128320000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogP6) / ((1 : Rat) - (q11EdgeS000G015082P01LogY ^ 2))))) + ((q11EdgeS000G015082P01LogUp - q11EdgeS000G015082P01LogDown) / q11EdgeS000G015082P01LogDown)) + ((q11EdgeS000G015082P01LogK : Rat) * L2.hi)) = N3.frac (2621386631137502890342642064877166027166826397503789456339667712679358605134481373377901133472902211329748375249209907806742727257487643907631074773648383139688944333449) (1849597263495468890283963235868433165604405854767595175522228847426680768310198270630901090747465013282006016639782317170504213711813620414555357184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1849597263495468890283963235868433165604405854767595175522228847426680768310198270630901090747465013282006016639782317170504213711813620414555357184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558309551336 : Int) * 1849597263495468890283963235868433165604405854767595175522228847426680768310198270630901090747465013282006016639782317170504213711813620414555357184000000000000000000000 ≤ (2621386631135872006836547901733639802352921225387493882961361404162966851915169508247309121393932957339053704729332237069545219254784826854609572859362311377579501587831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 530016574696024081694762844019456546761161088366704076057399905613535099917724455620386327636427790439624475172321856713540620478520566215261306284202741686839443193856 rfl
  have hInt114 : (2621386631135872006836547901733639802352921225387493882961361404162966851915169508247309121393932957339053704729332237069545219254784826854609572859362311377579501587831 : Int) * 1099511627776 < ((1558309551336 : Int)+1) * 1849597263495468890283963235868433165604405854767595175522228847426680768310198270630901090747465013282006016639782317170504213711813620414555357184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1319580688799444808589200391848976618843244766400891099464828941813145668392473815010514763111037222842381541467460460456963593233293054199294050899797258313160556806143 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogP6) / ((1 : Rat) - (q11EdgeS000G015082P01LogY ^ 2))))) + ((q11EdgeS000G015082P01LogK : Rat) * L2.lo))) = N3.frac (1558309551336) 1099511627776 := root129_rdn_cert (1558309551336 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1849597263495468890283963235868433165604405854767595175522228847426680768310198270630901090747465013282006016639782317170504213711813620414555357184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558309551338 : Int)-1) * 1849597263495468890283963235868433165604405854767595175522228847426680768310198270630901090747465013282006016639782317170504213711813620414555357184000000000000000000000 < (2621386631137502890342642064877166027166826397503789456339667712679358605134481373377901133472902211329748375249209907806742727257487643907631074773648383139688944333449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473594689699178525281824169832021854050347893923929623322719218454931479935324200480023548454043917476316375183933476005597392315109814705684741181904774381561314279423 rfl
  have hInt118 : (2621386631137502890342642064877166027166826397503789456339667712679358605134481373377901133472902211329748375249209907806742727257487643907631074773648383139688944333449 : Int) * 1099511627776 ≤ (1558309551338 : Int) * 1849597263495468890283963235868433165604405854767595175522228847426680768310198270630901090747465013282006016639782317170504213711813620414555357184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1376002573796290365002139066036411311554057960843665552199509628971749288374874070150877542293421095805689641455848841164906821396703805708870616002095225618438685720576 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogP6) / ((1 : Rat) - (q11EdgeS000G015082P01LogY ^ 2))))) + ((q11EdgeS000G015082P01LogUp - q11EdgeS000G015082P01LogDown) / q11EdgeS000G015082P01LogDown)) + ((q11EdgeS000G015082P01LogK : Rat) * L2.hi))) = N3.frac (1558309551338) 1099511627776 := root129_rup_cert (1558309551338 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G015082P01LogPositive.lo = N3.frac (194788693917) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G015082P01LogPositive.hi = N3.frac (779154775669) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558309551336 : Int) * 137438953472 = (194788693917 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogP6) / ((1 : Rat) - (q11EdgeS000G015082P01LogY ^ 2))))) + ((q11EdgeS000G015082P01LogK : Rat) * L2.lo))) = q11EdgeS000G015082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558309551338 : Int) * 549755813888 = (779154775669 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P01LogY * q11EdgeS000G015082P01LogP6) / ((1 : Rat) - (q11EdgeS000G015082P01LogY ^ 2))))) + ((q11EdgeS000G015082P01LogUp - q11EdgeS000G015082P01LogDown) / q11EdgeS000G015082P01LogDown)) + ((q11EdgeS000G015082P01LogK : Rat) * L2.hi))) = q11EdgeS000G015082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G015082P01LogValue : QI := ⟨((194788693917 : Rat) / 137438953472), ((779154775669 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082P01LogValue_exact : logI q11EdgeS000G015082P01LogArgument = q11EdgeS000G015082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082P01LogArgument q11EdgeS000G015082P01LogK q11EdgeS000G015082P01LogPositive q11EdgeS000G015082P01LogValue q11EdgeS000G015082P01LogK_exact q11EdgeS000G015082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P01LogArgument = N3.frac (25793909981728752817169058726709887995158529) (6251766952426759023310427590018614006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6251766952426759023310427590018614006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6251766952426759023310427590018614006249999 rfl
  have hInt7 : (0 : Int) * 6251766952426759023310427590018614006250000 < (25793909981728752817169058726709887995158529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25793909981728752817169058726709887995158528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P01LogPositive.lo = N3.frac (194788693917) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G015082P01LogPositive.hi = N3.frac (779154775669) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G015082P01LogValue.lo = N3.frac (194788693917) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G015082P01LogValue.hi = N3.frac (779154775669) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (194788693917 : Int) * 137438953472 = (194788693917 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G015082P01LogPositive.lo = q11EdgeS000G015082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779154775669 : Int) * 549755813888 = (779154775669 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G015082P01LogPositive.hi = q11EdgeS000G015082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082P01AtanMagnitude : Rat := ((5078314412433142345727 : Rat) / 68064015475000000000)
def q11EdgeS000G015082P01AtanReduced : Rat := ((68064015475000000000 : Rat) / 5078314412433142345727)
def q11EdgeS000G015082P01AtanRatio : Rat := ((68064015475000000000 : Rat) / 5078314412433142345727)
def q11EdgeS000G015082P01AtanDown : Rat := ((14736617383 : Rat) / 1099511627776)
def q11EdgeS000G015082P01AtanUp : Rat := ((1842077173 : Rat) / 137438953472)
def q11EdgeS000G015082P01AtanIndex : Nat := 0
theorem q11EdgeS000G015082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082P01AtanArgument = q11EdgeS000G015082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082P01AtanArgument = N3.frac (5078314412433142345727) (68064015475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (68064015475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68064015474999999999 rfl
  have hInt5 : (0 : Int) * 68064015475000000000 ≤ (5078314412433142345727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078314412433142345727 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082P01AtanMagnitude = N3.frac (5078314412433142345727) (68064015475000000000) := rfl
  have hInt8 : (68064015475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68064015475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078314412433142345727 : Int) * 68064015475000000000 = (5078314412433142345727 : Int) * 68064015475000000000 := rfl
  have hBridge11 : q11EdgeS000G015082P01AtanArgument = q11EdgeS000G015082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082P01AtanMagnitude = q11EdgeS000G015082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G015082P01AtanMagnitude = N3.frac (5078314412433142345727) (68064015475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (68064015475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68064015474999999999 rfl
  have hInt5 : (1 : Int) * 68064015475000000000 < (5078314412433142345727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010250396958142345726 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68064015475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5078314412433142345727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078314412433142345727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 68064015475000000000 * (5078314412433142345727 : Int) = (68064015475000000000 : Int) * 1 * (5078314412433142345727 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082P01AtanMagnitude) = N3.frac (68064015475000000000) (5078314412433142345727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082P01AtanReduced = N3.frac (68064015475000000000) (5078314412433142345727) := rfl
  have hInt14 : (5078314412433142345727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5078314412433142345727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (68064015475000000000 : Int) * 5078314412433142345727 = (68064015475000000000 : Int) * 5078314412433142345727 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082P01AtanMagnitude) = q11EdgeS000G015082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082P01AtanIndex_exact : atIdx q11EdgeS000G015082P01AtanReduced = q11EdgeS000G015082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G015082P01AtanReduced = N3.frac (68064015475000000000) (5078314412433142345727) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5078314412433142345727 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5078314412433142345726 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (68064015475000000000 : Int) * 8 < (1 : Int) * 5078314412433142345727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4533802288633142345726 rfl
  have hBridge13 : q11EdgeS000G015082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082P01AtanIndex]
theorem q11EdgeS000G015082P01AtanRatio_exact : (q11EdgeS000G015082P01AtanReduced - (q11EdgeS000G015082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082P01AtanReduced * ((q11EdgeS000G015082P01AtanIndex : Rat) / 4)) = q11EdgeS000G015082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G015082P01AtanReduced = N3.frac (68064015475000000000) (5078314412433142345727) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5078314412433142345727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5078314412433142345727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((68064015475000000000 : Int) * 1 - (0 : Int) * 5078314412433142345727) * (5078314412433142345727 : Int) = (68064015475000000000 : Int) * 5078314412433142345727 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082P01AtanReduced - ((q11EdgeS000G015082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (68064015475000000000) (5078314412433142345727) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5078314412433142345727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68064015475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5078314412433142345727 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082P01AtanReduced * ((q11EdgeS000G015082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082P01AtanReduced * ((q11EdgeS000G015082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5078314412433142345727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5078314412433142345727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68064015475000000000 : Int) * 1 * (5078314412433142345727 : Int) = (68064015475000000000 : Int) * 5078314412433142345727 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P01AtanReduced - ((q11EdgeS000G015082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P01AtanReduced * ((q11EdgeS000G015082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (68064015475000000000) (5078314412433142345727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082P01AtanRatio = N3.frac (68064015475000000000) (5078314412433142345727) := rfl
  have hInt35 : (5078314412433142345727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5078314412433142345727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (68064015475000000000 : Int) * 5078314412433142345727 = (68064015475000000000 : Int) * 5078314412433142345727 := rfl
  have hBridge38 : ((q11EdgeS000G015082P01AtanReduced - ((q11EdgeS000G015082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P01AtanReduced * ((q11EdgeS000G015082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082P01AtanDown_exact : rdn q11EdgeS000G015082P01AtanRatio = q11EdgeS000G015082P01AtanDown := by
  have hBridge1 : q11EdgeS000G015082P01AtanRatio = N3.frac (68064015475000000000) (5078314412433142345727) := rfl
  have hInt2 : 0 < (5078314412433142345727 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14736617383 : Int) * 5078314412433142345727 ≤ (68064015475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1286427016246096027559 rfl
  have hInt4 : (68064015475000000000 : Int) * 1099511627776 < ((14736617383 : Int)+1) * 5078314412433142345727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3791887396187046318167 rfl
  have hBridge5 : (rdn q11EdgeS000G015082P01AtanRatio) = N3.frac (14736617383) 1099511627776 := root129_rdn_cert (14736617383 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14736617383 : Int) * 1099511627776 = (14736617383 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082P01AtanRatio) = q11EdgeS000G015082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082P01AtanUp_exact : rup q11EdgeS000G015082P01AtanRatio = q11EdgeS000G015082P01AtanUp := by
  have hBridge1 : q11EdgeS000G015082P01AtanRatio = N3.frac (68064015475000000000) (5078314412433142345727) := rfl
  have hInt2 : 0 < (5078314412433142345727 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14736617384 : Int)-1) * 5078314412433142345727 < (68064015475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1286427016246096027558 rfl
  have hInt4 : (68064015475000000000 : Int) * 1099511627776 ≤ (14736617384 : Int) * 5078314412433142345727 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3791887396187046318168 rfl
  have hBridge5 : (rup q11EdgeS000G015082P01AtanRatio) = N3.frac (14736617384) 1099511627776 := root129_rup_cert (14736617384 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P01AtanUp = N3.frac (1842077173) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14736617384 : Int) * 137438953472 = (1842077173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082P01AtanRatio) = q11EdgeS000G015082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082P01AtanH0 : Rat := ((8946960117998966337052299503684253429673935441802093217198574513928689092496169916948681772486586760921446980303650146327093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G015082P01AtanH1 : Rat := ((2466799154803358901553291375230387358106452395900117486205672664608934780853948436836487553800448123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G015082P01AtanH2 : Rat := ((1224267929180417099500363422063800623403783673320846946131770717718206777813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G015082P01AtanH3 : Rat := ((144668449496837714738159134439206326053905320122719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G015082P01AtanH4 : Rat := ((13296229504733884481849735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G015082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P01AtanP1 : Rat := ((217167891892937768689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G015082P01AtanP2 : Rat := ((47161893269222705838209788549290068778721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G015082P01AtanP3 : Rat := ((10242048938956825979165897503391335809401361557709473023266769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G015082P01AtanP4 : Rat := ((2224244176737553964305116057075725863440806870038196625363876301228046692462395841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G015082P01AtanP5 : Rat := ((483034418917237487122364531063707697449978254110388257135279426776444977373962545710419668301613622449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G015082P01AtanP6 : Rat := ((104899566467986644852449297255258943173380834509312576410136267830573478782131902485010142382901289235141955346816539699361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G015082P01AtanH6_exact : hsum (-q11EdgeS000G015082P01AtanDown ^ 2) 6 0 = q11EdgeS000G015082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge8 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (-217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082P01AtanH5_exact : hsum (-q11EdgeS000G015082P01AtanDown ^ 2) 5 1 = q11EdgeS000G015082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge8 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (-217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-217167891892937768689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH6)) = q11EdgeS000G015082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P01AtanDown ^ 2) 5 0 q11EdgeS000G015082P01AtanH6 q11EdgeS000G015082P01AtanH5 q11EdgeS000G015082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6e85536232c2629b : q11EdgeS000G015082P01AtanH4 = N3.frac (13296229504733884481849735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanH4_exact : hsum (-q11EdgeS000G015082P01AtanDown ^ 2) 4 2 = q11EdgeS000G015082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge8 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (-217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P01AtanH4 = N3.frac (13296229504733884481849735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e85536232c2629b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-217167891892937768689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-217167891892937768689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH5) = N3.frac (-217167891892937768689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-217167891892937768689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296229504733884481849735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH5)) = N3.frac (13296229504733884481849735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296229504733884481849735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296229504733884481849735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH5)) = q11EdgeS000G015082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P01AtanDown ^ 2) 4 1 q11EdgeS000G015082P01AtanH5 q11EdgeS000G015082P01AtanH4 q11EdgeS000G015082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_decd713ec4fbacad : q11EdgeS000G015082P01AtanH3 = N3.frac (144668449496837714738159134439206326053905320122719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanH3_exact : hsum (-q11EdgeS000G015082P01AtanDown ^ 2) 3 3 = q11EdgeS000G015082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge8 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (-217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P01AtanH3 = N3.frac (144668449496837714738159134439206326053905320122719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_decd713ec4fbacad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P01AtanH4 = N3.frac (13296229504733884481849735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e85536232c2629b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-217167891892937768689 : Int) * (13296229504733884481849735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2887514131667737715094857100813270290285947415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH4) = N3.frac (-2887514131667737715094857100813270290285947415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2887514131667737715094857100813270290285947415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144668449496837714738159134439206326053905320122719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH4)) = N3.frac (144668449496837714738159134439206326053905320122719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144668449496837714738159134439206326053905320122719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144668449496837714738159134439206326053905320122719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH4)) = q11EdgeS000G015082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P01AtanDown ^ 2) 3 2 q11EdgeS000G015082P01AtanH4 q11EdgeS000G015082P01AtanH3 q11EdgeS000G015082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5148e23fce39d463 : q11EdgeS000G015082P01AtanH2 = N3.frac (1224267929180417099500363422063800623403783673320846946131770717718206777813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanH2_exact : hsum (-q11EdgeS000G015082P01AtanDown ^ 2) 2 4 = q11EdgeS000G015082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge8 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (-217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P01AtanH2 = N3.frac (1224267929180417099500363422063800623403783673320846946131770717718206777813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5148e23fce39d463
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P01AtanH3 = N3.frac (144668449496837714738159134439206326053905320122719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_decd713ec4fbacad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-217167891892937768689 : Int) * (144668449496837714738159134439206326053905320122719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-31417342200648180172349190208381612932533442791398369300475955515745391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH3) = N3.frac (-31417342200648180172349190208381612932533442791398369300475955515745391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-31417342200648180172349190208381612932533442791398369300475955515745391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224267929180417099500363422063800623403783673320846946131770717718206777813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH3)) = N3.frac (1224267929180417099500363422063800623403783673320846946131770717718206777813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224267929180417099500363422063800623403783673320846946131770717718206777813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224267929180417099500363422063800623403783673320846946131770717718206777813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH3)) = q11EdgeS000G015082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P01AtanDown ^ 2) 2 3 q11EdgeS000G015082P01AtanH3 q11EdgeS000G015082P01AtanH2 q11EdgeS000G015082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_356564e38eb9d4fd : q11EdgeS000G015082P01AtanH1 = N3.frac (2466799154803358901553291375230387358106452395900117486205672664608934780853948436836487553800448123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanH1_exact : hsum (-q11EdgeS000G015082P01AtanDown ^ 2) 1 5 = q11EdgeS000G015082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge8 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (-217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P01AtanH1 = N3.frac (2466799154803358901553291375230387358106452395900117486205672664608934780853948436836487553800448123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_356564e38eb9d4fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P01AtanH2 = N3.frac (1224267929180417099500363422063800623403783673320846946131770717718206777813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5148e23fce39d463
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-217167891892937768689 : Int) * (1224267929180417099500363422063800623403783673320846946131770717718206777813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-265871685292243612958695395445334259671327421816463083160392425729002422691398440033656611297157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH2) = N3.frac (-265871685292243612958695395445334259671327421816463083160392425729002422691398440033656611297157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-265871685292243612958695395445334259671327421816463083160392425729002422691398440033656611297157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466799154803358901553291375230387358106452395900117486205672664608934780853948436836487553800448123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH2)) = N3.frac (2466799154803358901553291375230387358106452395900117486205672664608934780853948436836487553800448123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466799154803358901553291375230387358106452395900117486205672664608934780853948436836487553800448123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466799154803358901553291375230387358106452395900117486205672664608934780853948436836487553800448123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH2)) = q11EdgeS000G015082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P01AtanDown ^ 2) 1 4 q11EdgeS000G015082P01AtanH2 q11EdgeS000G015082P01AtanH1 q11EdgeS000G015082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a30e74d7407333f1 : q11EdgeS000G015082P01AtanH0 = N3.frac (8946960117998966337052299503684253429673935441802093217198574513928689092496169916948681772486586760921446980303650146327093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanH0_exact : hsum (-q11EdgeS000G015082P01AtanDown ^ 2) 0 6 = q11EdgeS000G015082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge8 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (-217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P01AtanH0 = N3.frac (8946960117998966337052299503684253429673935441802093217198574513928689092496169916948681772486586760921446980303650146327093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a30e74d7407333f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P01AtanH1 = N3.frac (2466799154803358901553291375230387358106452395900117486205672664608934780853948436836487553800448123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_356564e38eb9d4fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-217167891892937768689 : Int) * (2466799154803358901553291375230387358106452395900117486205672664608934780853948436836487553800448123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-535709572171926105460427306182714878495130351166254759660156484654917792184822443039376629090825003957510581919918220747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH1) = N3.frac (-535709572171926105460427306182714878495130351166254759660156484654917792184822443039376629090825003957510581919918220747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-535709572171926105460427306182714878495130351166254759660156484654917792184822443039376629090825003957510581919918220747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946960117998966337052299503684253429673935441802093217198574513928689092496169916948681772486586760921446980303650146327093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH1)) = N3.frac (8946960117998966337052299503684253429673935441802093217198574513928689092496169916948681772486586760921446980303650146327093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946960117998966337052299503684253429673935441802093217198574513928689092496169916948681772486586760921446980303650146327093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946960117998966337052299503684253429673935441802093217198574513928689092496169916948681772486586760921446980303650146327093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P01AtanDown ^ 2)) * q11EdgeS000G015082P01AtanH1)) = q11EdgeS000G015082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P01AtanDown ^ 2) 0 5 q11EdgeS000G015082P01AtanH1 q11EdgeS000G015082P01AtanH0 q11EdgeS000G015082P01AtanH1_exact hBridge33
theorem q11EdgeS000G015082P01AtanP0_exact : (q11EdgeS000G015082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G015082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_902aa2c8580b73f5 : q11EdgeS000G015082P01AtanP1 = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanP1_exact : (q11EdgeS000G015082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G015082P01AtanP1 = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_902aa2c8580b73f5
  have hBridge2 : q11EdgeS000G015082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge10 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (217167891892937768689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P01AtanP0 * (q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217167891892937768689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (217167891892937768689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P01AtanP0 * (q11EdgeS000G015082P01AtanDown ^ 2)) = q11EdgeS000G015082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P01AtanDown ^ 2) 0 q11EdgeS000G015082P01AtanP0 q11EdgeS000G015082P01AtanP1 q11EdgeS000G015082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_719514c41a78ccf0 : q11EdgeS000G015082P01AtanP2 = N3.frac (47161893269222705838209788549290068778721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanP2_exact : (q11EdgeS000G015082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G015082P01AtanP2 = N3.frac (47161893269222705838209788549290068778721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_719514c41a78ccf0
  have hBridge2 : q11EdgeS000G015082P01AtanP1 = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_902aa2c8580b73f5
  have hBridge3 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge10 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217167891892937768689 : Int) * (217167891892937768689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (47161893269222705838209788549290068778721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P01AtanP1 * (q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (47161893269222705838209788549290068778721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47161893269222705838209788549290068778721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (47161893269222705838209788549290068778721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P01AtanP1 * (q11EdgeS000G015082P01AtanDown ^ 2)) = q11EdgeS000G015082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P01AtanDown ^ 2) 1 q11EdgeS000G015082P01AtanP1 q11EdgeS000G015082P01AtanP2 q11EdgeS000G015082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8499b1aeac57af3 : q11EdgeS000G015082P01AtanP3 = N3.frac (10242048938956825979165897503391335809401361557709473023266769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanP3_exact : (q11EdgeS000G015082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G015082P01AtanP3 = N3.frac (10242048938956825979165897503391335809401361557709473023266769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8499b1aeac57af3
  have hBridge2 : q11EdgeS000G015082P01AtanP2 = N3.frac (47161893269222705838209788549290068778721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_719514c41a78ccf0
  have hBridge3 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge10 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47161893269222705838209788549290068778721 : Int) * (217167891892937768689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10242048938956825979165897503391335809401361557709473023266769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P01AtanP2 * (q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (10242048938956825979165897503391335809401361557709473023266769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10242048938956825979165897503391335809401361557709473023266769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10242048938956825979165897503391335809401361557709473023266769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P01AtanP2 * (q11EdgeS000G015082P01AtanDown ^ 2)) = q11EdgeS000G015082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P01AtanDown ^ 2) 2 q11EdgeS000G015082P01AtanP2 q11EdgeS000G015082P01AtanP3 q11EdgeS000G015082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0ce701063376e3d8 : q11EdgeS000G015082P01AtanP4 = N3.frac (2224244176737553964305116057075725863440806870038196625363876301228046692462395841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanP4_exact : (q11EdgeS000G015082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G015082P01AtanP4 = N3.frac (2224244176737553964305116057075725863440806870038196625363876301228046692462395841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ce701063376e3d8
  have hBridge2 : q11EdgeS000G015082P01AtanP3 = N3.frac (10242048938956825979165897503391335809401361557709473023266769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8499b1aeac57af3
  have hBridge3 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge10 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10242048938956825979165897503391335809401361557709473023266769 : Int) * (217167891892937768689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2224244176737553964305116057075725863440806870038196625363876301228046692462395841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P01AtanP3 * (q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (2224244176737553964305116057075725863440806870038196625363876301228046692462395841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2224244176737553964305116057075725863440806870038196625363876301228046692462395841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2224244176737553964305116057075725863440806870038196625363876301228046692462395841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P01AtanP3 * (q11EdgeS000G015082P01AtanDown ^ 2)) = q11EdgeS000G015082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P01AtanDown ^ 2) 3 q11EdgeS000G015082P01AtanP3 q11EdgeS000G015082P01AtanP4 q11EdgeS000G015082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_777d935d10bc23c8 : q11EdgeS000G015082P01AtanP5 = N3.frac (483034418917237487122364531063707697449978254110388257135279426776444977373962545710419668301613622449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanP5_exact : (q11EdgeS000G015082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G015082P01AtanP5 = N3.frac (483034418917237487122364531063707697449978254110388257135279426776444977373962545710419668301613622449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_777d935d10bc23c8
  have hBridge2 : q11EdgeS000G015082P01AtanP4 = N3.frac (2224244176737553964305116057075725863440806870038196625363876301228046692462395841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ce701063376e3d8
  have hBridge3 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge10 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2224244176737553964305116057075725863440806870038196625363876301228046692462395841 : Int) * (217167891892937768689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (483034418917237487122364531063707697449978254110388257135279426776444977373962545710419668301613622449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P01AtanP4 * (q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (483034418917237487122364531063707697449978254110388257135279426776444977373962545710419668301613622449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (483034418917237487122364531063707697449978254110388257135279426776444977373962545710419668301613622449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (483034418917237487122364531063707697449978254110388257135279426776444977373962545710419668301613622449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P01AtanP4 * (q11EdgeS000G015082P01AtanDown ^ 2)) = q11EdgeS000G015082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P01AtanDown ^ 2) 4 q11EdgeS000G015082P01AtanP4 q11EdgeS000G015082P01AtanP5 q11EdgeS000G015082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c72eb42a004156d7 : q11EdgeS000G015082P01AtanP6 = N3.frac (104899566467986644852449297255258943173380834509312576410136267830573478782131902485010142382901289235141955346816539699361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanP6_exact : (q11EdgeS000G015082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G015082P01AtanP6 = N3.frac (104899566467986644852449297255258943173380834509312576410136267830573478782131902485010142382901289235141955346816539699361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c72eb42a004156d7
  have hBridge2 : q11EdgeS000G015082P01AtanP5 = N3.frac (483034418917237487122364531063707697449978254110388257135279426776444977373962545710419668301613622449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_777d935d10bc23c8
  have hBridge3 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14736617383 : Int) * (14736617383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (217167891892937768689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P01AtanDown ^ 2) = (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanDown) := pow_two q11EdgeS000G015082P01AtanDown
  have hBridge10 : (q11EdgeS000G015082P01AtanDown ^ 2) = N3.frac (217167891892937768689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (483034418917237487122364531063707697449978254110388257135279426776444977373962545710419668301613622449 : Int) * (217167891892937768689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (104899566467986644852449297255258943173380834509312576410136267830573478782131902485010142382901289235141955346816539699361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P01AtanP5 * (q11EdgeS000G015082P01AtanDown ^ 2)) = N3.frac (104899566467986644852449297255258943173380834509312576410136267830573478782131902485010142382901289235141955346816539699361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104899566467986644852449297255258943173380834509312576410136267830573478782131902485010142382901289235141955346816539699361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (104899566467986644852449297255258943173380834509312576410136267830573478782131902485010142382901289235141955346816539699361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P01AtanP5 * (q11EdgeS000G015082P01AtanDown ^ 2)) = q11EdgeS000G015082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P01AtanDown ^ 2) 5 q11EdgeS000G015082P01AtanP5 q11EdgeS000G015082P01AtanP6 q11EdgeS000G015082P01AtanP5_exact hBridge19
def q11EdgeS000G015082P01AtanSeries : QI := ⟨((2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977 : Rat) / (45045 * 2 ^ 520)), ((2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G015082P01AtanShifted : QI := ⟨((2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977 : Rat) / (45045 * 2 ^ 520)), ((2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G015082P01AtanPositive : QI := ⟨((4592751914691889518045211241572307312181104181515271289557224137514999425024077773874911374163944170376593419683401571695938715453143743582792234003191748194093731535540530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4592751914694571615751473002463400201492418650719789846511401798345429197570978370603286072149676703790299779211792749281163597350529037413275071185993616936308954709844218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G015082P01AtanValue : QI := ⟨((1712373091113 : Rat) / 1099511627776), ((1712373091115 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8ecdc6b14d0482b1 : q11EdgeS000G015082P01AtanSeries.lo = N3.frac (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b86c23eaef4076f0 : q11EdgeS000G015082P01AtanSeries.hi = N3.frac (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanSeries_exact : atser q11EdgeS000G015082P01AtanRatio = q11EdgeS000G015082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082P01AtanRatio q11EdgeS000G015082P01AtanDown q11EdgeS000G015082P01AtanUp q11EdgeS000G015082P01AtanH0 q11EdgeS000G015082P01AtanP6 q11EdgeS000G015082P01AtanSeries
    q11EdgeS000G015082P01AtanDown_exact q11EdgeS000G015082P01AtanUp_exact q11EdgeS000G015082P01AtanH0_exact q11EdgeS000G015082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P01AtanDown = N3.frac (14736617383) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082P01AtanUp = N3.frac (1842077173) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G015082P01AtanH0 = N3.frac (8946960117998966337052299503684253429673935441802093217198574513928689092496169916948681772486586760921446980303650146327093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a30e74d7407333f1
  have hBridge7 : q11EdgeS000G015082P01AtanP6 = N3.frac (104899566467986644852449297255258943173380834509312576410136267830573478782131902485010142382901289235141955346816539699361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c72eb42a004156d7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14736617383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14736617383 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14736617383 : Int) * (8946960117998966337052299503684253429673935441802093217198574513928689092496169916948681772486586760921446980303650146327093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (131847927999911298498636753846115641635110285053680511750354907744782295302881552459027610127361085595332660667455629364714332307657619 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanH0) = N3.frac (131847927999911298498636753846115641635110285053680511750354907744782295302881552459027610127361085595332660667455629364714332307657619) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14736617383 : Int) * (104899566467986644852449297255258943173380834509312576410136267830573478782131902485010142382901289235141955346816539699361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1545864774681295903544451784057983130135053188708981988906129861910772826279546663959461361171168180915703713636506412645512906592263 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanP6) = N3.frac (1545864774681295903544451784057983130135053188708981988906129861910772826279546663959461361171168180915703713636506412645512906592263) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1545864774681295903544451784057983130135053188708981988906129861910772826279546663959461361171168180915703713636506412645512906592263 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1545864774681295903544451784057983130135053188708981988906129861910772826279546663959461361171168180915703713636506412645512906592263 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanP6) / (13 : Rat)) = N3.frac (1545864774681295903544451784057983130135053188708981988906129861910772826279546663959461361171168180915703713636506412645512906592263) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((131847927999911298498636753846115641635110285053680511750354907744782295302881552459027610127361085595332660667455629364714332307657619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1545864774681295903544451784057983130135053188708981988906129861910772826279546663959461361171168180915703713636506412645512906592263 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanH0) - ((q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanP6) / (13 : Rat))) = N3.frac (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((131847927999911298498636753846115641635110285053680511750354907744782295302881552459027610127361085595332660667455629364714332307657619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1545864774681295903544451784057983130135053188708981988906129861910772826279546663959461361171168180915703713636506412645512906592263 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2072126737483183961295600507117110867635661334944537234363255923293809470715083539949126106028655486472100317237229336998609612220932259118021429144320068005567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanH0) + ((q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanP6) / (13 : Rat))) = N3.frac (2072126737483183961295600507117110867635661334944537234363255923293809470715083539949126106028655486472100317237229336998609612220932259118021429144320068005567) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1842077173 : Int) * 1099511627776 - (14736617383 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G015082P01AtanUp - q11EdgeS000G015082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2072126737483183961295600507117110867635661334944537234363255923293809470715083539949126106028655486472100317237229336998609612220932259118021429144320068005567 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanH0) + ((q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P01AtanUp - q11EdgeS000G015082P01AtanDown)) = N3.frac (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082P01AtanSeries.lo = N3.frac (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ecdc6b14d0482b1
  have hBridge52 : q11EdgeS000G015082P01AtanSeries.hi = N3.frac (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b86c23eaef4076f0
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanH0) - ((q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanP6) / (13 : Rat))) = q11EdgeS000G015082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanH0) + ((q11EdgeS000G015082P01AtanDown * q11EdgeS000G015082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P01AtanUp - q11EdgeS000G015082P01AtanDown)) = q11EdgeS000G015082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f014f8cafc3c6be0 : q11EdgeS000G015082P01AtanShifted.lo = N3.frac (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81ba9e4536a2c4e6 : q11EdgeS000G015082P01AtanShifted.hi = N3.frac (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanShifted_exact : atanS q11EdgeS000G015082P01AtanReduced = q11EdgeS000G015082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082P01AtanReduced q11EdgeS000G015082P01AtanRatio q11EdgeS000G015082P01AtanIndex q11EdgeS000G015082P01AtanSeries q11EdgeS000G015082P01AtanShifted
    q11EdgeS000G015082P01AtanIndex_exact q11EdgeS000G015082P01AtanRatio_exact q11EdgeS000G015082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P01AtanSeries.lo = N3.frac (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ecdc6b14d0482b1
  have hBridge5 : q11EdgeS000G015082P01AtanSeries.hi = N3.frac (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b86c23eaef4076f0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082P01AtanSeries.lo) = N3.frac (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082P01AtanSeries.hi) = N3.frac (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082P01AtanShifted.lo = N3.frac (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f014f8cafc3c6be0
  have hBridge17 : q11EdgeS000G015082P01AtanShifted.hi = N3.frac (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81ba9e4536a2c4e6
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082P01AtanSeries.lo) = q11EdgeS000G015082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082P01AtanSeries.hi) = q11EdgeS000G015082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c7a31d9708abd5d2 : q11EdgeS000G015082P01AtanPositive.lo = N3.frac (4592751914691889518045211241572307312181104181515271289557224137514999425024077773874911374163944170376593419683401571695938715453143743582792234003191748194093731535540530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_659e0a2453513f81 : q11EdgeS000G015082P01AtanPositive.hi = N3.frac (4592751914694571615751473002463400201492418650719789846511401798345429197570978370603286072149676703790299779211792749281163597350529037413275071185993616936308954709844218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P01AtanPositive_exact : atanP q11EdgeS000G015082P01AtanMagnitude = q11EdgeS000G015082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082P01AtanMagnitude q11EdgeS000G015082P01AtanReduced q11EdgeS000G015082P01AtanShifted q11EdgeS000G015082P01AtanPositive
    q11EdgeS000G015082P01AtanReduced_exact q11EdgeS000G015082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P01AtanMagnitude = N3.frac (5078314412433142345727) (68064015475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (68064015475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68064015474999999999 rfl
  have hInt7 : (1 : Int) * 68064015475000000000 < (5078314412433142345727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010250396958142345726 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082P01AtanShifted.lo = N3.frac (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f014f8cafc3c6be0
  have hBridge24 : q11EdgeS000G015082P01AtanShifted.hi = N3.frac (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81ba9e4536a2c4e6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2072126737623803124744584377179694914851694511186982837699599548784260195961408409924262448386974674884595313078123741110973373549257713182494969955941908983487 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4592751914691889518045211241572307312181104181515271289557224137514999425024077773874911374163944170376593419683401571695938715453143743582792234003191748194093731535540530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P01AtanShifted.hi) = N3.frac (4592751914691889518045211241572307312181104181515271289557224137514999425024077773874911374163944170376593419683401571695938715453143743582792234003191748194093731535540530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2072126737483183961295589794274222326255049771893673712540164087375211717469900420469183064372969369213719078169996420803115866394196758128581795739877383622977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4592751914694571615751473002463400201492418650719789846511401798345429197570978370603286072149676703790299779211792749281163597350529037413275071185993616936308954709844218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P01AtanShifted.lo) = N3.frac (4592751914694571615751473002463400201492418650719789846511401798345429197570978370603286072149676703790299779211792749281163597350529037413275071185993616936308954709844218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082P01AtanPositive.lo = N3.frac (4592751914691889518045211241572307312181104181515271289557224137514999425024077773874911374163944170376593419683401571695938715453143743582792234003191748194093731535540530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7a31d9708abd5d2
  have hBridge46 : q11EdgeS000G015082P01AtanPositive.hi = N3.frac (4592751914694571615751473002463400201492418650719789846511401798345429197570978370603286072149676703790299779211792749281163597350529037413275071185993616936308954709844218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_659e0a2453513f81
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4592751914691889518045211241572307312181104181515271289557224137514999425024077773874911374163944170376593419683401571695938715453143743582792234003191748194093731535540530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4592751914691889518045211241572307312181104181515271289557224137514999425024077773874911374163944170376593419683401571695938715453143743582792234003191748194093731535540530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P01AtanShifted.hi) = q11EdgeS000G015082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4592751914694571615751473002463400201492418650719789846511401798345429197570978370603286072149676703790299779211792749281163597350529037413275071185993616936308954709844218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4592751914694571615751473002463400201492418650719789846511401798345429197570978370603286072149676703790299779211792749281163597350529037413275071185993616936308954709844218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P01AtanShifted.lo) = q11EdgeS000G015082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082P01AtanValue_exact : atanI q11EdgeS000G015082P01AtanArgument = q11EdgeS000G015082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082P01AtanArgument q11EdgeS000G015082P01AtanMagnitude q11EdgeS000G015082P01AtanPositive q11EdgeS000G015082P01AtanValue
    q11EdgeS000G015082P01AtanMagnitude_exact q11EdgeS000G015082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P01AtanArgument = N3.frac (5078314412433142345727) (68064015475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (68064015475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68064015474999999999 rfl
  have hInt7 : (0 : Int) * 68064015475000000000 ≤ (5078314412433142345727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078314412433142345727 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P01AtanPositive.lo = N3.frac (4592751914691889518045211241572307312181104181515271289557224137514999425024077773874911374163944170376593419683401571695938715453143743582792234003191748194093731535540530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7a31d9708abd5d2
  have hBridge10 : q11EdgeS000G015082P01AtanPositive.hi = N3.frac (4592751914694571615751473002463400201492418650719789846511401798345429197570978370603286072149676703790299779211792749281163597350529037413275071185993616936308954709844218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_659e0a2453513f81
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712373091113 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4592751914691889518045211241572307312181104181515271289557224137514999425024077773874911374163944170376593419683401571695938715453143743582792234003191748194093731535540530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2882353092240299974260445940696121333867727336536042263741273994592974760958514498341988553172694123352924729146145542775736148037663361271088472256234010560112748749737951232 rfl
  have hInt13 : (4592751914691889518045211241572307312181104181515271289557224137514999425024077773874911374163944170376593419683401571695938715453143743582792234003191748194093731535540530557 : Int) * 1099511627776 < ((1712373091113 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66644506413334236434436657175862742364245482744154805104223198924832176222456808152349473003712931824309084584373325196467678384524789330655198249034827839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G015082P01AtanPositive.lo) = N3.frac (1712373091113) 1099511627776 := root129_rdn_cert (1712373091113 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712373091115 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4592751914694571615751473002463400201492418650719789846511401798345429197570978370603286072149676703790299779211792749281163597350529037413275071185993616936308954709844218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2882353108452810388875202329126500906917376928342289698057651927771280236258547500992816764460876462520162268623721536814992139413709729562605574998718932665878453218101428223 rfl
  have hInt17 : (4592751914694571615751473002463400201492418650719789846511401798345429197570978370603286072149676703790299779211792749281163597350529037413275071185993616936308954709844218499 : Int) * 1099511627776 ≤ (1712373091115 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66644490200823821819680268745483169314595890937907370787845265746526700922423805501521261715530592657071545106797331157211687008478421039138095506549905734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G015082P01AtanPositive.hi) = N3.frac (1712373091115) 1099511627776 := root129_rup_cert (1712373091115 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082P01AtanValue.lo = N3.frac (1712373091113) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G015082P01AtanValue.hi = N3.frac (1712373091115) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712373091113 : Int) * 1099511627776 = (1712373091113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082P01AtanPositive.lo) = q11EdgeS000G015082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712373091115 : Int) * 1099511627776 = (1712373091115 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082P01AtanPositive.hi) = q11EdgeS000G015082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082P01 : EV := ⟨⟨((-604043353009 : Rat) / 1099511627776), ((-302021676503 : Rat) / 549755813888)⟩, ⟨((194788693917 : Rat) / 274877906944), ((779154775669 : Rat) / 1099511627776)⟩, ⟨((1712373091113 : Rat) / 1099511627776), ((1712373091115 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G015082P01AtU_exact : edge q11EdgeS000G015082P01U q11EdgeS000G015082Y = q11EdgeS000G015082P01 := by
  refine q11Edge082_exact q11EdgeS000G015082P01U q11EdgeS000G015082Y q11EdgeS000G015082P01LogArgument q11EdgeS000G015082P01AtanArgument q11EdgeS000G015082P01LogValue q11EdgeS000G015082P01AtanValue q11EdgeS000G015082P01
    q11EdgeS000G015082P01LogArgument_exact q11EdgeS000G015082P01AtanArgument_exact q11EdgeS000G015082P01LogValue_exact q11EdgeS000G015082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P01U = N3.frac (5078314412433142345727) (2500353365511914802500) := rfl
  have hBridge5 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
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
  have hInt17 : 0 < (2500353365511914802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500353365511914802499 rfl
  have hInt18 : (0 : Int) * 2500353365511914802500 ≤ (5078314412433142345727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078314412433142345727 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082P01LogValue.lo = N3.frac (194788693917) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G015082P01LogValue.hi = N3.frac (779154775669) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (194788693917 : Int) * (274877906944 : Int) = (194788693917 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.lo) = N3.frac (194788693917) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (779154775669 : Int) * (1099511627776 : Int) = (779154775669 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.hi) = N3.frac (779154775669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082P01AtanValue.lo = N3.frac (1712373091113) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G015082P01AtanValue.hi = N3.frac (1712373091115) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((194788693917 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80089213027 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.lo) - (1 : Rat)) = N3.frac (-80089213027) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687291899732301336004851138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5078314412433142345727 : Int) * (-80089213027 : Int) * (687291899732301336004851138560000 : Int) = (-406718204795442274721944186185629 : Int) * 2500353365511914802500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.lo) - (1 : Rat))) = N3.frac (-406718204795442274721944186185629) (687291899732301336004851138560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (1712373091113 : Int) * (8591148746653766700060639232 : Int) = (364221839289027553042734375 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082P01AtanValue.lo) = N3.frac (364221839289027553042734375) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687291899732301336004851138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687291899732301336004851138560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-406718204795442274721944186185629 : Int) * 8591148746653766700060639232 + (364221839289027553042734375 : Int) * 687291899732301336004851138560000) * (687291899732301336004851138560000 : Int) = (-377580457652320070478525436185629 : Int) * 687291899732301336004851138560000 * 8591148746653766700060639232 := rfl
  have hBridge57 : ((q11EdgeS000G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P01AtanValue.lo)) = N3.frac (-377580457652320070478525436185629) (687291899732301336004851138560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((779154775669 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320356852107 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320356852107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5078314412433142345727 : Int) * (-320356852107 : Int) * (2749167598929205344019404554240000 : Int) = (-1626872819176690784475343602396789 : Int) * 2500353365511914802500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1626872819176690784475343602396789) (2749167598929205344019404554240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (1712373091115 : Int) * (8591148746653766700060639232 : Int) = (364221839289452953139453125 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082P01AtanValue.hi) = N3.frac (364221839289452953139453125) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1626872819176690784475343602396789 : Int) * 8591148746653766700060639232 + (364221839289452953139453125 : Int) * 2749167598929205344019404554240000) * (2749167598929205344019404554240000 : Int) = (-1510321830604065839470718602396789 : Int) * 2749167598929205344019404554240000 * 8591148746653766700060639232 := rfl
  have hBridge77 : ((q11EdgeS000G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P01AtanValue.hi)) = N3.frac (-1510321830604065839470718602396789) (2749167598929205344019404554240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687291899732301336004851138560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-604043353009 : Int) * 687291899732301336004851138560000 ≤ (-377580457652320070478525436185629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515252349542072433012297638608896 rfl
  have hInt80 : (-377580457652320070478525436185629 : Int) * 1099511627776 < ((-604043353009 : Int)+1) * 687291899732301336004851138560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172039550190228902992553499951103 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P01AtanValue.lo))) = N3.frac (-604043353009) 1099511627776 := root129_rdn_cert (-604043353009 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749167598929205344019404554240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-604043353006 : Int)-1) * 2749167598929205344019404554240000 < (-1510321830604065839470718602396789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296014299178340604998590174068735 rfl
  have hInt84 : (-1510321830604065839470718602396789 : Int) * 1099511627776 ≤ (-604043353006 : Int) * 2749167598929205344019404554240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 453153299750864739020814380171264 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P01AtanValue.hi))) = N3.frac (-604043353006) 1099511627776 := root129_rup_cert (-604043353006 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082P01.g.lo = N3.frac (-604043353009) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-604043353009 : Int) * 1099511627776 = (-604043353009 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P01AtanValue.lo))) = q11EdgeS000G015082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082P01.g.hi = N3.frac (-302021676503) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-604043353006 : Int) * 549755813888 = (-302021676503 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P01AtanValue.hi))) = q11EdgeS000G015082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082P01.l.lo = N3.frac (194788693917) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (194788693917 : Int) * 274877906944 = (194788693917 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.lo) = q11EdgeS000G015082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082P01.l.hi = N3.frac (779154775669) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (779154775669 : Int) * 1099511627776 = (779154775669 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P01LogValue.hi) = q11EdgeS000G015082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082P01.a.lo = N3.frac (1712373091113) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1712373091113 : Int) * 1099511627776 = (1712373091113 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G015082P01AtanValue.lo = q11EdgeS000G015082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082P01.a.hi = N3.frac (1712373091115) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1712373091115 : Int) * 1099511627776 = (1712373091115 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G015082P01AtanValue.hi = q11EdgeS000G015082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082P01_exact : edge (q11EdgeS000G015082X - pinnedEdge 1) q11EdgeS000G015082Y = q11EdgeS000G015082P01 := by
  rw [q11EdgeS000G015082P01U_exact]
  exact q11EdgeS000G015082P01AtU_exact

end Li2Lean.P0.Q11Data
end
