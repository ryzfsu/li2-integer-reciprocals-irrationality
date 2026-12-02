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
def q11EdgeS000G015082P05U : Rat := ((3828137729677184944477 : Rat) / 2500353365511914802500)
def q11EdgeS000G015082P05LogArgument : Rat := ((14659271187580572951860552194492317572803529 : Rat) / 6251766952426759023310427590018614006250000)
def q11EdgeS000G015082P05AtanArgument : Rat := ((3828137729677184944477 : Rat) / 68064015475000000000)
theorem q11EdgeS000G015082P05U_exact : q11EdgeS000G015082X - pinnedEdge 5 = q11EdgeS000G015082P05U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 32 - (28 : Int) * 5000706731023829605000) * (2500353365511914802500 : Int) = (3828137729677184944477 : Int) * 5000706731023829605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G015082X - pinnedEdge 5) = N3.frac (3828137729677184944477) (2500353365511914802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082P05U = N3.frac (3828137729677184944477) (2500353365511914802500) := rfl
  have hInt9 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3828137729677184944477 : Int) * 2500353365511914802500 = (3828137729677184944477 : Int) * 2500353365511914802500 := rfl
  have hBridge12 : (q11EdgeS000G015082X - pinnedEdge 5) = q11EdgeS000G015082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082P05LogArgument_exact : q11EdgeS000G015082P05U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082P05LogArgument := by
  have hBridge1 : q11EdgeS000G015082P05U = N3.frac (3828137729677184944477) (2500353365511914802500) := rfl
  have hInt2 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3828137729677184944477 : Int) * (3828137729677184944477 : Int) * (6251766952426759023310427590018614006250000 : Int) = (14654638477377991912384927194492317572803529 : Int) * 2500353365511914802500 * 2500353365511914802500 := rfl
  have hBridge6 : (q11EdgeS000G015082P05U * q11EdgeS000G015082P05U) = N3.frac (14654638477377991912384927194492317572803529) (6251766952426759023310427590018614006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05U ^ 2) = (q11EdgeS000G015082P05U * q11EdgeS000G015082P05U) := pow_two q11EdgeS000G015082P05U
  have hBridge8 : (q11EdgeS000G015082P05U ^ 2) = N3.frac (14654638477377991912384927194492317572803529) (6251766952426759023310427590018614006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14654638477377991912384927194492317572803529 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 6251766952426759023310427590018614006250000) * (6251766952426759023310427590018614006250000 : Int) = (14659271187580572951860552194492317572803529 : Int) * 6251766952426759023310427590018614006250000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082P05U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (14659271187580572951860552194492317572803529) (6251766952426759023310427590018614006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082P05LogArgument = N3.frac (14659271187580572951860552194492317572803529) (6251766952426759023310427590018614006250000) := rfl
  have hInt23 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14659271187580572951860552194492317572803529 : Int) * 6251766952426759023310427590018614006250000 = (14659271187580572951860552194492317572803529 : Int) * 6251766952426759023310427590018614006250000 := rfl
  have hBridge26 : ((q11EdgeS000G015082P05U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082P05AtanArgument_exact : q11EdgeS000G015082P05U / q11EdgeS000G015082Y = q11EdgeS000G015082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G015082P05U = N3.frac (3828137729677184944477) (2500353365511914802500) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68064015475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3828137729677184944477 : Int) * 1000141346204765921 * (68064015475000000000 : Int) = (3828137729677184944477 : Int) * 2500353365511914802500 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082P05U / q11EdgeS000G015082Y) = N3.frac (3828137729677184944477) (68064015475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082P05AtanArgument = N3.frac (3828137729677184944477) (68064015475000000000) := rfl
  have hInt10 : (68064015475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68064015475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3828137729677184944477 : Int) * 68064015475000000000 = (3828137729677184944477 : Int) * 68064015475000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082P05U / q11EdgeS000G015082Y) = q11EdgeS000G015082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082P05LogK : Int := 1
def q11EdgeS000G015082P05LogDown : Rat := ((1289078691521 : Rat) / 1099511627776)
def q11EdgeS000G015082P05LogUp : Rat := ((644539345761 : Rat) / 549755813888)
def q11EdgeS000G015082P05LogY : Rat := ((189567063745 : Rat) / 2388590319297)
theorem q11EdgeS000G015082P05LogK_exact : logRed q11EdgeS000G015082P05LogArgument = q11EdgeS000G015082P05LogK := by
  have hBridge1 : q11EdgeS000G015082P05LogArgument = N3.frac (14659271187580572951860552194492317572803529) (6251766952426759023310427590018614006250000) := rfl
  have hInt2 : (6251766952426759023310427590018614006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1318953318068497441060208673837211514851431 : Int) * 14659271187580572951860552194492317572803529 + (3092708752654329313951700344334926427329054 : Int) * 6251766952426759023310427590018614006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082P05LogArgument.num = (14659271187580572951860552194492317572803529 : Int) ∧ q11EdgeS000G015082P05LogArgument.den = (6251766952426759023310427590018614006250000 : Nat) := N3.canonical hInt2 (-1318953318068497441060208673837211514851431) (3092708752654329313951700344334926427329054) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14659271187580572951860552194492317572803529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14659271187580572951860552194492317572803529 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14659271187580572951860552194492317572803529 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6251766952426759023310427590018614006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6251766952426759023310427590018614006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6251766952426759023310427590018614006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12503533904853518046620855180037228012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14659271187580572951860552194492317572803529 : Int) * 1 * (12503533904853518046620855180037228012500000 : Int) = (14659271187580572951860552194492317572803529 : Int) * 6251766952426759023310427590018614006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082P05LogArgument / pow2z (1 : Int)) = N3.frac (14659271187580572951860552194492317572803529) (12503533904853518046620855180037228012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12503533904853518046620855180037228012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12503533904853518046620855180037228012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14659271187580572951860552194492317572803529 : Int) * 3 ≤ (4 : Int) * 12503533904853518046620855180037228012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6036322056672353330901764136671959331589413 rfl
  have hBridge42 : (q11EdgeS000G015082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12503533904853518046620855180037228012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12503533904853518046620855180037228012499999 rfl
  have hInt45 : (2 : Int) * 12503533904853518046620855180037228012500000 ≤ (14659271187580572951860552194492317572803529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18970745753034682762339946223402496693410587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G015082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G015082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14659271187580572951860552194492317572803529 : Int) - (Nat.log2 6251766952426759023310427590018614006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G015082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G015082P05LogDown_exact : rdn (q11EdgeS000G015082P05LogArgument / pow2z q11EdgeS000G015082P05LogK) = q11EdgeS000G015082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G015082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P05LogArgument = N3.frac (14659271187580572951860552194492317572803529) (6251766952426759023310427590018614006250000) := rfl
  have hInt10 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12503533904853518046620855180037228012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14659271187580572951860552194492317572803529 : Int) * 1 * (12503533904853518046620855180037228012500000 : Int) = (14659271187580572951860552194492317572803529 : Int) * 6251766952426759023310427590018614006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P05LogArgument / pow2z q11EdgeS000G015082P05LogK) = N3.frac (14659271187580572951860552194492317572803529) (12503533904853518046620855180037228012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12503533904853518046620855180037228012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289078691521 : Int) * 12503533904853518046620855180037228012500000 ≤ (14659271187580572951860552194492317572803529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9499646743341160056032269978510126614721504 rfl
  have hInt18 : (14659271187580572951860552194492317572803529 : Int) * 1099511627776 < ((1289078691521 : Int)+1) * 12503533904853518046620855180037228012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3003887161512357990588585201527101397778495 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082P05LogArgument / pow2z q11EdgeS000G015082P05LogK)) = N3.frac (1289078691521) 1099511627776 := root129_rdn_cert (1289078691521 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P05LogDown = N3.frac (1289078691521) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289078691521 : Int) * 1099511627776 = (1289078691521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082P05LogArgument / pow2z q11EdgeS000G015082P05LogK)) = q11EdgeS000G015082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P05LogUp_exact : rup (q11EdgeS000G015082P05LogArgument / pow2z q11EdgeS000G015082P05LogK) = q11EdgeS000G015082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G015082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P05LogArgument = N3.frac (14659271187580572951860552194492317572803529) (6251766952426759023310427590018614006250000) := rfl
  have hInt10 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12503533904853518046620855180037228012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14659271187580572951860552194492317572803529 : Int) * 1 * (12503533904853518046620855180037228012500000 : Int) = (14659271187580572951860552194492317572803529 : Int) * 6251766952426759023310427590018614006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P05LogArgument / pow2z q11EdgeS000G015082P05LogK) = N3.frac (14659271187580572951860552194492317572803529) (12503533904853518046620855180037228012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12503533904853518046620855180037228012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289078691522 : Int)-1) * 12503533904853518046620855180037228012500000 < (14659271187580572951860552194492317572803529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9499646743341160056032269978510126614721503 rfl
  have hInt18 : (14659271187580572951860552194492317572803529 : Int) * 1099511627776 ≤ (1289078691522 : Int) * 12503533904853518046620855180037228012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3003887161512357990588585201527101397778496 rfl
  have hBridge19 : (rup (q11EdgeS000G015082P05LogArgument / pow2z q11EdgeS000G015082P05LogK)) = N3.frac (1289078691522) 1099511627776 := root129_rup_cert (1289078691522 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P05LogUp = N3.frac (644539345761) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289078691522 : Int) * 549755813888 = (644539345761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082P05LogArgument / pow2z q11EdgeS000G015082P05LogK)) = q11EdgeS000G015082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P05LogY_exact : logCoordinate q11EdgeS000G015082P05LogDown = q11EdgeS000G015082P05LogY := by
  have hBridge1 : q11EdgeS000G015082P05LogDown = N3.frac (1289078691521) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289078691521 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189567063745 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082P05LogDown - (1 : Rat)) = N3.frac (189567063745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289078691521 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388590319297 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082P05LogDown + (1 : Rat)) = N3.frac (2388590319297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189567063745 : Int) * 1099511627776 * (2388590319297 : Int) = (189567063745 : Int) * 1099511627776 * (2388590319297 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082P05LogDown - (1 : Rat)) / (q11EdgeS000G015082P05LogDown + (1 : Rat))) = N3.frac (189567063745) (2388590319297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082P05LogDown = ((q11EdgeS000G015082P05LogDown - (1 : Rat)) / (q11EdgeS000G015082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082P05LogDown = N3.frac (189567063745) (2388590319297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt23 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189567063745 : Int) * 2388590319297 = (189567063745 : Int) * 2388590319297 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082P05LogDown = q11EdgeS000G015082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082P05LogH0 : Rat := ((22212754636079963511148169485971453434327547187882045008530562885249881900741241369333142115052498099152299641729066649714988 : Rat) / 22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513)
def q11EdgeS000G015082P05LogH1 : Rat := ((1299957276945784411505102267503070831459030174319889196908987671969430105482336797482104946205103059 : Rat) / 3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457)
def q11EdgeS000G015082P05LogH2 : Rat := ((684038454283899484641187046747721816261851245038116087134810795911939521248 : Rat) / 3404798709773223219854604935604962542570980400759576074771968355605679874365)
def q11EdgeS000G015082P05LogH3 : Rat := ((17134575129966278429033640997356308221606331001371 : Rat) / 119354308709644747509437166704082388139568018577497)
def q11EdgeS000G015082P05LogH4 : Rat := ((2336385996027588761375612 : Rat) / 20919666949277596172105433)
def q11EdgeS000G015082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P05LogP1 : Rat := ((35935671656900893425025 : Rat) / 5705363713439344410574209)
def q11EdgeS000G015082P05LogP2 : Rat := ((1291372497432590202974306916146053275296250625 : Rat) / 32551175102630385684391954555658833128973095975681)
def q11EdgeS000G015082P05LogP3 : Rat := ((46406338054489653519882222149809278741091801996202543447097046890625 : Rat) / 185716293260357630173887541942088865958417112768704149533016455760309811329)
def q11EdgeS000G015082P05LogP4 : Rat := ((1667642927125285190372469382005148925909205631264487073895261924838407373091858182812890625 : Rat) / 1059579000562104299993270628393640877245889040661888373354584505073681154469861166098222557343413761)
def q11EdgeS000G015082P05LogP5 : Rat := ((59927868670127353124921126706084829799875848550954359804083222446762901000985652122491797126496502623876962890625 : Rat) / 6045283581329356587561639567798557977188952044241481107371390574466196761196594716617198171293494653383082155642030282290049)
def q11EdgeS000G015082P05LogP6 : Rat := ((2153548211627574560462210583267085091492209441918083597882066626381637272703657317647787679132657411874741891607505057067729980712890625 : Rat) / 34490541582367156928104774966496326368114822685637432691291046976925750214450209046720769734059098250425413708966868795301314292675846593139576746241)
theorem q11EdgeS000G015082P05LogH6_exact : hsum (q11EdgeS000G015082P05LogY ^ 2) 6 0 = q11EdgeS000G015082P05LogH6 := by
  have hBridge1 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt2 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge6 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge8 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082P05LogH5_exact : hsum (q11EdgeS000G015082P05LogY ^ 2) 5 1 = q11EdgeS000G015082P05LogH5 := by
  have hBridge1 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt2 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge6 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge8 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35935671656900893425025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5705363713439344410574209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH6)) = q11EdgeS000G015082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P05LogY ^ 2) 5 0 q11EdgeS000G015082P05LogH6 q11EdgeS000G015082P05LogH5 q11EdgeS000G015082P05LogH6_exact hBridge32
theorem q11EdgeS000G015082P05LogH4_exact : hsum (q11EdgeS000G015082P05LogY ^ 2) 4 2 = q11EdgeS000G015082P05LogH4 := by
  have hBridge1 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt2 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge6 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge8 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P05LogH4 = N3.frac (2336385996027588761375612) (20919666949277596172105433) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62759000847832788516316299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35935671656900893425025 : Int) * (1 : Int) * (62759000847832788516316299 : Int) = (35935671656900893425025 : Int) * 5705363713439344410574209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH5) = N3.frac (35935671656900893425025) (62759000847832788516316299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62759000847832788516316299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20919666949277596172105433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62759000847832788516316299 + (35935671656900893425025 : Int) * 9) * (20919666949277596172105433 : Int) = (2336385996027588761375612 : Int) * 9 * 62759000847832788516316299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH5)) = N3.frac (2336385996027588761375612) (20919666949277596172105433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20919666949277596172105433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20919666949277596172105433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2336385996027588761375612 : Int) * 20919666949277596172105433 = (2336385996027588761375612 : Int) * 20919666949277596172105433 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH5)) = q11EdgeS000G015082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P05LogY ^ 2) 4 1 q11EdgeS000G015082P05LogH5 q11EdgeS000G015082P05LogH4 q11EdgeS000G015082P05LogH5_exact hBridge32
theorem q11EdgeS000G015082P05LogH3_exact : hsum (q11EdgeS000G015082P05LogY ^ 2) 3 3 = q11EdgeS000G015082P05LogH3 := by
  have hBridge1 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt2 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge6 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge8 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P05LogH3 = N3.frac (17134575129966278429033640997356308221606331001371) (119354308709644747509437166704082388139568018577497) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P05LogH4 = N3.frac (2336385996027588761375612) (20919666949277596172105433) := rfl
  have hInt19 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20919666949277596172105433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119354308709644747509437166704082388139568018577497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35935671656900893425025 : Int) * (2336385996027588761375612 : Int) * (119354308709644747509437166704082388139568018577497 : Int) = (83959600017028784828331468201681344525185490300 : Int) * 5705363713439344410574209 * 20919666949277596172105433 := rfl
  have hBridge23 : ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH4) = N3.frac (83959600017028784828331468201681344525185490300) (119354308709644747509437166704082388139568018577497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119354308709644747509437166704082388139568018577497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119354308709644747509437166704082388139568018577497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119354308709644747509437166704082388139568018577497 + (83959600017028784828331468201681344525185490300 : Int) * 7) * (119354308709644747509437166704082388139568018577497 : Int) = (17134575129966278429033640997356308221606331001371 : Int) * 7 * 119354308709644747509437166704082388139568018577497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH4)) = N3.frac (17134575129966278429033640997356308221606331001371) (119354308709644747509437166704082388139568018577497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119354308709644747509437166704082388139568018577497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119354308709644747509437166704082388139568018577497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17134575129966278429033640997356308221606331001371 : Int) * 119354308709644747509437166704082388139568018577497 = (17134575129966278429033640997356308221606331001371 : Int) * 119354308709644747509437166704082388139568018577497 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH4)) = q11EdgeS000G015082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P05LogY ^ 2) 3 2 q11EdgeS000G015082P05LogH4 q11EdgeS000G015082P05LogH3 q11EdgeS000G015082P05LogH4_exact hBridge32
theorem q11EdgeS000G015082P05LogH2_exact : hsum (q11EdgeS000G015082P05LogY ^ 2) 2 4 = q11EdgeS000G015082P05LogH2 := by
  have hBridge1 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt2 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge6 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge8 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P05LogH2 = N3.frac (684038454283899484641187046747721816261851245038116087134810795911939521248) (3404798709773223219854604935604962542570980400759576074771968355605679874365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P05LogH3 = N3.frac (17134575129966278429033640997356308221606331001371) (119354308709644747509437166704082388139568018577497) := rfl
  have hInt19 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119354308709644747509437166704082388139568018577497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (680959741954644643970920987120992508514196080151915214954393671121135974873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35935671656900893425025 : Int) * (17134575129966278429033640997356308221606331001371 : Int) * (680959741954644643970920987120992508514196080151915214954393671121135974873 : Int) = (615742465850968134053211925345861549531032977240174436083424958160709275 : Int) * 5705363713439344410574209 * 119354308709644747509437166704082388139568018577497 := rfl
  have hBridge23 : ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH3) = N3.frac (615742465850968134053211925345861549531032977240174436083424958160709275) (680959741954644643970920987120992508514196080151915214954393671121135974873) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (680959741954644643970920987120992508514196080151915214954393671121135974873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3404798709773223219854604935604962542570980400759576074771968355605679874365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 680959741954644643970920987120992508514196080151915214954393671121135974873 + (615742465850968134053211925345861549531032977240174436083424958160709275 : Int) * 5) * (3404798709773223219854604935604962542570980400759576074771968355605679874365 : Int) = (684038454283899484641187046747721816261851245038116087134810795911939521248 : Int) * 5 * 680959741954644643970920987120992508514196080151915214954393671121135974873 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH3)) = N3.frac (684038454283899484641187046747721816261851245038116087134810795911939521248) (3404798709773223219854604935604962542570980400759576074771968355605679874365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3404798709773223219854604935604962542570980400759576074771968355605679874365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3404798709773223219854604935604962542570980400759576074771968355605679874365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (684038454283899484641187046747721816261851245038116087134810795911939521248 : Int) * 3404798709773223219854604935604962542570980400759576074771968355605679874365 = (684038454283899484641187046747721816261851245038116087134810795911939521248 : Int) * 3404798709773223219854604935604962542570980400759576074771968355605679874365 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH3)) = q11EdgeS000G015082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P05LogY ^ 2) 2 3 q11EdgeS000G015082P05LogH3 q11EdgeS000G015082P05LogH2 q11EdgeS000G015082P05LogH3_exact hBridge32
theorem q11EdgeS000G015082P05LogH1_exact : hsum (q11EdgeS000G015082P05LogY ^ 2) 1 5 = q11EdgeS000G015082P05LogH1 := by
  have hBridge1 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt2 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge6 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge8 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P05LogH1 = N3.frac (1299957276945784411505102267503070831459030174319889196908987671969430105482336797482104946205103059) (3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P05LogH2 = N3.frac (684038454283899484641187046747721816261851245038116087134810795911939521248) (3404798709773223219854604935604962542570980400759576074771968355605679874365) := rfl
  have hInt19 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3404798709773223219854604935604962542570980400759576074771968355605679874365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35935671656900893425025 : Int) * (684038454283899484641187046747721816261851245038116087134810795911939521248 : Int) * (3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 : Int) = (4916276258768044846660388355287537047388013510914518364495499101597583352506483362055153896486240 : Int) * 5705363713439344410574209 * 3404798709773223219854604935604962542570980400759576074771968355605679874365 := rfl
  have hBridge23 : ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH2) = N3.frac (4916276258768044846660388355287537047388013510914518364495499101597583352506483362055153896486240) (3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 + (4916276258768044846660388355287537047388013510914518364495499101597583352506483362055153896486240 : Int) * 3) * (3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 : Int) = (1299957276945784411505102267503070831459030174319889196908987671969430105482336797482104946205103059 : Int) * 3 * 3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH2)) = N3.frac (1299957276945784411505102267503070831459030174319889196908987671969430105482336797482104946205103059) (3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1299957276945784411505102267503070831459030174319889196908987671969430105482336797482104946205103059 : Int) * 3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 = (1299957276945784411505102267503070831459030174319889196908987671969430105482336797482104946205103059 : Int) * 3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH2)) = q11EdgeS000G015082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P05LogY ^ 2) 1 4 q11EdgeS000G015082P05LogH2 q11EdgeS000G015082P05LogH1 q11EdgeS000G015082P05LogH2_exact hBridge32
theorem q11EdgeS000G015082P05LogH0_exact : hsum (q11EdgeS000G015082P05LogY ^ 2) 0 6 = q11EdgeS000G015082P05LogH0 := by
  have hBridge1 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt2 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge6 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge8 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P05LogH0 = N3.frac (22212754636079963511148169485971453434327547187882045008530562885249881900741241369333142115052498099152299641729066649714988) (22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P05LogH1 = N3.frac (1299957276945784411505102267503070831459030174319889196908987671969430105482336797482104946205103059) (3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457) := rfl
  have hInt19 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35935671656900893425025 : Int) * (1299957276945784411505102267503070831459030174319889196908987671969430105482336797482104946205103059 : Int) * (22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 : Int) = (46714837872322690088824404043407517968056358996614281502130778873827109687060741736748820309684370080998404374955614651475 : Int) * 5705363713439344410574209 * 3885123002061049099975325637443349883234926482426924035633476518603497566389490942360149376925850457 := rfl
  have hBridge23 : ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH1) = N3.frac (46714837872322690088824404043407517968056358996614281502130778873827109687060741736748820309684370080998404374955614651475) (22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 + (46714837872322690088824404043407517968056358996614281502130778873827109687060741736748820309684370080998404374955614651475 : Int) * 1) * (22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 : Int) = (22212754636079963511148169485971453434327547187882045008530562885249881900741241369333142115052498099152299641729066649714988 : Int) * 1 * 22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH1)) = N3.frac (22212754636079963511148169485971453434327547187882045008530562885249881900741241369333142115052498099152299641729066649714988) (22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22212754636079963511148169485971453434327547187882045008530562885249881900741241369333142115052498099152299641729066649714988 : Int) * 22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 = (22212754636079963511148169485971453434327547187882045008530562885249881900741241369333142115052498099152299641729066649714988 : Int) * 22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P05LogY ^ 2) * q11EdgeS000G015082P05LogH1)) = q11EdgeS000G015082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P05LogY ^ 2) 0 5 q11EdgeS000G015082P05LogH1 q11EdgeS000G015082P05LogH0 q11EdgeS000G015082P05LogH1_exact hBridge32
theorem q11EdgeS000G015082P05LogP0_exact : (q11EdgeS000G015082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P05LogP0 := by
  have hBridge1 : q11EdgeS000G015082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082P05LogP1_exact : (q11EdgeS000G015082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P05LogP1 := by
  have hBridge1 : q11EdgeS000G015082P05LogP1 = N3.frac (35935671656900893425025) (5705363713439344410574209) := rfl
  have hBridge2 : q11EdgeS000G015082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt4 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge8 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge10 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35935671656900893425025 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 1 * 5705363713439344410574209 := rfl
  have hBridge15 : (q11EdgeS000G015082P05LogP0 * (q11EdgeS000G015082P05LogY ^ 2)) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35935671656900893425025 : Int) * 5705363713439344410574209 = (35935671656900893425025 : Int) * 5705363713439344410574209 := rfl
  have hBridge19 : (q11EdgeS000G015082P05LogP0 * (q11EdgeS000G015082P05LogY ^ 2)) = q11EdgeS000G015082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P05LogY ^ 2) 0 q11EdgeS000G015082P05LogP0 q11EdgeS000G015082P05LogP1 q11EdgeS000G015082P05LogP0_exact hBridge19
theorem q11EdgeS000G015082P05LogP2_exact : (q11EdgeS000G015082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P05LogP2 := by
  have hBridge1 : q11EdgeS000G015082P05LogP2 = N3.frac (1291372497432590202974306916146053275296250625) (32551175102630385684391954555658833128973095975681) := rfl
  have hBridge2 : q11EdgeS000G015082P05LogP1 = N3.frac (35935671656900893425025) (5705363713439344410574209) := rfl
  have hBridge3 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt4 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge8 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge10 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge9.trans hBridge8
  have hInt11 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32551175102630385684391954555658833128973095975681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35935671656900893425025 : Int) * (35935671656900893425025 : Int) * (32551175102630385684391954555658833128973095975681 : Int) = (1291372497432590202974306916146053275296250625 : Int) * 5705363713439344410574209 * 5705363713439344410574209 := rfl
  have hBridge15 : (q11EdgeS000G015082P05LogP1 * (q11EdgeS000G015082P05LogY ^ 2)) = N3.frac (1291372497432590202974306916146053275296250625) (32551175102630385684391954555658833128973095975681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32551175102630385684391954555658833128973095975681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32551175102630385684391954555658833128973095975681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1291372497432590202974306916146053275296250625 : Int) * 32551175102630385684391954555658833128973095975681 = (1291372497432590202974306916146053275296250625 : Int) * 32551175102630385684391954555658833128973095975681 := rfl
  have hBridge19 : (q11EdgeS000G015082P05LogP1 * (q11EdgeS000G015082P05LogY ^ 2)) = q11EdgeS000G015082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P05LogY ^ 2) 1 q11EdgeS000G015082P05LogP1 q11EdgeS000G015082P05LogP2 q11EdgeS000G015082P05LogP1_exact hBridge19
theorem q11EdgeS000G015082P05LogP3_exact : (q11EdgeS000G015082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P05LogP3 := by
  have hBridge1 : q11EdgeS000G015082P05LogP3 = N3.frac (46406338054489653519882222149809278741091801996202543447097046890625) (185716293260357630173887541942088865958417112768704149533016455760309811329) := rfl
  have hBridge2 : q11EdgeS000G015082P05LogP2 = N3.frac (1291372497432590202974306916146053275296250625) (32551175102630385684391954555658833128973095975681) := rfl
  have hBridge3 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt4 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge8 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge10 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge9.trans hBridge8
  have hInt11 : (32551175102630385684391954555658833128973095975681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185716293260357630173887541942088865958417112768704149533016455760309811329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1291372497432590202974306916146053275296250625 : Int) * (35935671656900893425025 : Int) * (185716293260357630173887541942088865958417112768704149533016455760309811329 : Int) = (46406338054489653519882222149809278741091801996202543447097046890625 : Int) * 32551175102630385684391954555658833128973095975681 * 5705363713439344410574209 := rfl
  have hBridge15 : (q11EdgeS000G015082P05LogP2 * (q11EdgeS000G015082P05LogY ^ 2)) = N3.frac (46406338054489653519882222149809278741091801996202543447097046890625) (185716293260357630173887541942088865958417112768704149533016455760309811329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185716293260357630173887541942088865958417112768704149533016455760309811329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185716293260357630173887541942088865958417112768704149533016455760309811329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46406338054489653519882222149809278741091801996202543447097046890625 : Int) * 185716293260357630173887541942088865958417112768704149533016455760309811329 = (46406338054489653519882222149809278741091801996202543447097046890625 : Int) * 185716293260357630173887541942088865958417112768704149533016455760309811329 := rfl
  have hBridge19 : (q11EdgeS000G015082P05LogP2 * (q11EdgeS000G015082P05LogY ^ 2)) = q11EdgeS000G015082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P05LogY ^ 2) 2 q11EdgeS000G015082P05LogP2 q11EdgeS000G015082P05LogP3 q11EdgeS000G015082P05LogP2_exact hBridge19
theorem q11EdgeS000G015082P05LogP4_exact : (q11EdgeS000G015082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P05LogP4 := by
  have hBridge1 : q11EdgeS000G015082P05LogP4 = N3.frac (1667642927125285190372469382005148925909205631264487073895261924838407373091858182812890625) (1059579000562104299993270628393640877245889040661888373354584505073681154469861166098222557343413761) := rfl
  have hBridge2 : q11EdgeS000G015082P05LogP3 = N3.frac (46406338054489653519882222149809278741091801996202543447097046890625) (185716293260357630173887541942088865958417112768704149533016455760309811329) := rfl
  have hBridge3 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt4 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge8 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge10 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge9.trans hBridge8
  have hInt11 : (185716293260357630173887541942088865958417112768704149533016455760309811329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1059579000562104299993270628393640877245889040661888373354584505073681154469861166098222557343413761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46406338054489653519882222149809278741091801996202543447097046890625 : Int) * (35935671656900893425025 : Int) * (1059579000562104299993270628393640877245889040661888373354584505073681154469861166098222557343413761 : Int) = (1667642927125285190372469382005148925909205631264487073895261924838407373091858182812890625 : Int) * 185716293260357630173887541942088865958417112768704149533016455760309811329 * 5705363713439344410574209 := rfl
  have hBridge15 : (q11EdgeS000G015082P05LogP3 * (q11EdgeS000G015082P05LogY ^ 2)) = N3.frac (1667642927125285190372469382005148925909205631264487073895261924838407373091858182812890625) (1059579000562104299993270628393640877245889040661888373354584505073681154469861166098222557343413761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1059579000562104299993270628393640877245889040661888373354584505073681154469861166098222557343413761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1059579000562104299993270628393640877245889040661888373354584505073681154469861166098222557343413761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1667642927125285190372469382005148925909205631264487073895261924838407373091858182812890625 : Int) * 1059579000562104299993270628393640877245889040661888373354584505073681154469861166098222557343413761 = (1667642927125285190372469382005148925909205631264487073895261924838407373091858182812890625 : Int) * 1059579000562104299993270628393640877245889040661888373354584505073681154469861166098222557343413761 := rfl
  have hBridge19 : (q11EdgeS000G015082P05LogP3 * (q11EdgeS000G015082P05LogY ^ 2)) = q11EdgeS000G015082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P05LogY ^ 2) 3 q11EdgeS000G015082P05LogP3 q11EdgeS000G015082P05LogP4 q11EdgeS000G015082P05LogP3_exact hBridge19
theorem q11EdgeS000G015082P05LogP5_exact : (q11EdgeS000G015082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P05LogP5 := by
  have hBridge1 : q11EdgeS000G015082P05LogP5 = N3.frac (59927868670127353124921126706084829799875848550954359804083222446762901000985652122491797126496502623876962890625) (6045283581329356587561639567798557977188952044241481107371390574466196761196594716617198171293494653383082155642030282290049) := rfl
  have hBridge2 : q11EdgeS000G015082P05LogP4 = N3.frac (1667642927125285190372469382005148925909205631264487073895261924838407373091858182812890625) (1059579000562104299993270628393640877245889040661888373354584505073681154469861166098222557343413761) := rfl
  have hBridge3 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt4 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge8 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge10 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge9.trans hBridge8
  have hInt11 : (1059579000562104299993270628393640877245889040661888373354584505073681154469861166098222557343413761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6045283581329356587561639567798557977188952044241481107371390574466196761196594716617198171293494653383082155642030282290049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1667642927125285190372469382005148925909205631264487073895261924838407373091858182812890625 : Int) * (35935671656900893425025 : Int) * (6045283581329356587561639567798557977188952044241481107371390574466196761196594716617198171293494653383082155642030282290049 : Int) = (59927868670127353124921126706084829799875848550954359804083222446762901000985652122491797126496502623876962890625 : Int) * 1059579000562104299993270628393640877245889040661888373354584505073681154469861166098222557343413761 * 5705363713439344410574209 := rfl
  have hBridge15 : (q11EdgeS000G015082P05LogP4 * (q11EdgeS000G015082P05LogY ^ 2)) = N3.frac (59927868670127353124921126706084829799875848550954359804083222446762901000985652122491797126496502623876962890625) (6045283581329356587561639567798557977188952044241481107371390574466196761196594716617198171293494653383082155642030282290049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6045283581329356587561639567798557977188952044241481107371390574466196761196594716617198171293494653383082155642030282290049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6045283581329356587561639567798557977188952044241481107371390574466196761196594716617198171293494653383082155642030282290049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59927868670127353124921126706084829799875848550954359804083222446762901000985652122491797126496502623876962890625 : Int) * 6045283581329356587561639567798557977188952044241481107371390574466196761196594716617198171293494653383082155642030282290049 = (59927868670127353124921126706084829799875848550954359804083222446762901000985652122491797126496502623876962890625 : Int) * 6045283581329356587561639567798557977188952044241481107371390574466196761196594716617198171293494653383082155642030282290049 := rfl
  have hBridge19 : (q11EdgeS000G015082P05LogP4 * (q11EdgeS000G015082P05LogY ^ 2)) = q11EdgeS000G015082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P05LogY ^ 2) 4 q11EdgeS000G015082P05LogP4 q11EdgeS000G015082P05LogP5 q11EdgeS000G015082P05LogP4_exact hBridge19
theorem q11EdgeS000G015082P05LogP6_exact : (q11EdgeS000G015082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P05LogP6 := by
  have hBridge1 : q11EdgeS000G015082P05LogP6 = N3.frac (2153548211627574560462210583267085091492209441918083597882066626381637272703657317647787679132657411874741891607505057067729980712890625) (34490541582367156928104774966496326368114822685637432691291046976925750214450209046720769734059098250425413708966868795301314292675846593139576746241) := rfl
  have hBridge2 : q11EdgeS000G015082P05LogP5 = N3.frac (59927868670127353124921126706084829799875848550954359804083222446762901000985652122491797126496502623876962890625) (6045283581329356587561639567798557977188952044241481107371390574466196761196594716617198171293494653383082155642030282290049) := rfl
  have hBridge3 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hInt4 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge8 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge10 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge9.trans hBridge8
  have hInt11 : (6045283581329356587561639567798557977188952044241481107371390574466196761196594716617198171293494653383082155642030282290049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34490541582367156928104774966496326368114822685637432691291046976925750214450209046720769734059098250425413708966868795301314292675846593139576746241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59927868670127353124921126706084829799875848550954359804083222446762901000985652122491797126496502623876962890625 : Int) * (35935671656900893425025 : Int) * (34490541582367156928104774966496326368114822685637432691291046976925750214450209046720769734059098250425413708966868795301314292675846593139576746241 : Int) = (2153548211627574560462210583267085091492209441918083597882066626381637272703657317647787679132657411874741891607505057067729980712890625 : Int) * 6045283581329356587561639567798557977188952044241481107371390574466196761196594716617198171293494653383082155642030282290049 * 5705363713439344410574209 := rfl
  have hBridge15 : (q11EdgeS000G015082P05LogP5 * (q11EdgeS000G015082P05LogY ^ 2)) = N3.frac (2153548211627574560462210583267085091492209441918083597882066626381637272703657317647787679132657411874741891607505057067729980712890625) (34490541582367156928104774966496326368114822685637432691291046976925750214450209046720769734059098250425413708966868795301314292675846593139576746241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34490541582367156928104774966496326368114822685637432691291046976925750214450209046720769734059098250425413708966868795301314292675846593139576746241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34490541582367156928104774966496326368114822685637432691291046976925750214450209046720769734059098250425413708966868795301314292675846593139576746241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2153548211627574560462210583267085091492209441918083597882066626381637272703657317647787679132657411874741891607505057067729980712890625 : Int) * 34490541582367156928104774966496326368114822685637432691291046976925750214450209046720769734059098250425413708966868795301314292675846593139576746241 = (2153548211627574560462210583267085091492209441918083597882066626381637272703657317647787679132657411874741891607505057067729980712890625 : Int) * 34490541582367156928104774966496326368114822685637432691291046976925750214450209046720769734059098250425413708966868795301314292675846593139576746241 := rfl
  have hBridge19 : (q11EdgeS000G015082P05LogP5 * (q11EdgeS000G015082P05LogY ^ 2)) = q11EdgeS000G015082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P05LogY ^ 2) 5 q11EdgeS000G015082P05LogP5 q11EdgeS000G015082P05LogP6 q11EdgeS000G015082P05LogP5_exact hBridge19
def q11EdgeS000G015082P05LogPositive : QI := ⟨((937013534027 : Rat) / 1099511627776), ((937013534029 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G015082P05LogPositive_exact : logPos q11EdgeS000G015082P05LogArgument q11EdgeS000G015082P05LogK = q11EdgeS000G015082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082P05LogArgument q11EdgeS000G015082P05LogK q11EdgeS000G015082P05LogDown q11EdgeS000G015082P05LogUp q11EdgeS000G015082P05LogY q11EdgeS000G015082P05LogH0 q11EdgeS000G015082P05LogP6 q11EdgeS000G015082P05LogPositive
    q11EdgeS000G015082P05LogDown_exact q11EdgeS000G015082P05LogUp_exact q11EdgeS000G015082P05LogY_exact q11EdgeS000G015082P05LogH0_exact q11EdgeS000G015082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P05LogDown = N3.frac (1289078691521) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082P05LogUp = N3.frac (644539345761) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G015082P05LogY = N3.frac (189567063745) (2388590319297) := rfl
  have hBridge7 : q11EdgeS000G015082P05LogH0 = N3.frac (22212754636079963511148169485971453434327547187882045008530562885249881900741241369333142115052498099152299641729066649714988) (22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513) := rfl
  have hBridge8 : q11EdgeS000G015082P05LogP6 = N3.frac (2153548211627574560462210583267085091492209441918083597882066626381637272703657317647787679132657411874741891607505057067729980712890625) (34490541582367156928104774966496326368114822685637432691291046976925750214450209046720769734059098250425413708966868795301314292675846593139576746241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289078691521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289078691520 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388590319297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388590319296 rfl
  have hInt15 : (0 : Int) * 2388590319297 ≤ (189567063745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189567063745 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G015082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189567063745 : Int) * (22212754636079963511148169485971453434327547187882045008530562885249881900741241369333142115052498099152299641729066649714988 : Int) * (52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361 : Int) = (4210806674049814719835099063087214396435469308974731117673072283248895482531536665410806839465301031183495316646994639605874716277910060 : Int) * 2388590319297 * 22166039798207640821059345081928045916359490828885430727028432106376054791054180627596393294742813729071301237354111035063513 := rfl
  have hBridge21 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogH0) = N3.frac (4210806674049814719835099063087214396435469308974731117673072283248895482531536665410806839465301031183495316646994639605874716277910060) (52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4210806674049814719835099063087214396435469308974731117673072283248895482531536665410806839465301031183495316646994639605874716277910060 : Int) * (52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361 : Int) = (8421613348099629439670198126174428792870938617949462235346144566497790965063073330821613678930602062366990633293989279211749432555820120 : Int) * 1 * 52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogH0)) = N3.frac (8421613348099629439670198126174428792870938617949462235346144566497790965063073330821613678930602062366990633293989279211749432555820120) (52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34490541582367156928104774966496326368114822685637432691291046976925750214450209046720769734059098250425413708966868795301314292675846593139576746241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82383773730952822991987890110293792676992904678645254408066227929772504296194891050215161369877835265851532997184494167763072039666350122427051269991226534512577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189567063745 : Int) * (2153548211627574560462210583267085091492209441918083597882066626381637272703657317647787679132657411874741891607505057067729980712890625 : Int) * (82383773730952822991987890110293792676992904678645254408066227929772504296194891050215161369877835265851532997184494167763072039666350122427051269991226534512577 : Int) = (408241811111535176902880230301805149899242824446976228467948671155624931572082155229173880428366073908105916121781791673568232036248157652587890625 : Int) * 2388590319297 * 34490541582367156928104774966496326368114822685637432691291046976925750214450209046720769734059098250425413708966868795301314292675846593139576746241 := rfl
  have hBridge31 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogP6) = N3.frac (408241811111535176902880230301805149899242824446976228467948671155624931572082155229173880428366073908105916121781791673568232036248157652587890625) (82383773730952822991987890110293792676992904678645254408066227929772504296194891050215161369877835265851532997184494167763072039666350122427051269991226534512577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388590319297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189567063745 : Int) * (189567063745 : Int) * (5705363713439344410574209 : Int) = (35935671656900893425025 : Int) * 2388590319297 * 2388590319297 := rfl
  have hBridge36 : (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) = N3.frac (35935671656900893425025) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G015082P05LogY ^ 2) = (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogY) := pow_two q11EdgeS000G015082P05LogY
  have hBridge38 : (q11EdgeS000G015082P05LogY ^ 2) = N3.frac (35935671656900893425025) (5705363713439344410574209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5705363713439344410574209 - (35935671656900893425025 : Int) * 1) * (5705363713439344410574209 : Int) = (5669428041782443517149184 : Int) * 1 * 5705363713439344410574209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G015082P05LogY ^ 2)) = N3.frac (5669428041782443517149184) (5705363713439344410574209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82383773730952822991987890110293792676992904678645254408066227929772504296194891050215161369877835265851532997184494167763072039666350122427051269991226534512577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5705363713439344410574209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81864873203072671403730825043874814182937484202795490994329730148786504904373160531534164380663335479745456029404370456770480800404399355300918827936121201098752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5669428041782443517149184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (408241811111535176902880230301805149899242824446976228467948671155624931572082155229173880428366073908105916121781791673568232036248157652587890625 : Int) * 5705363713439344410574209 * (81864873203072671403730825043874814182937484202795490994329730148786504904373160531534164380663335479745456029404370456770480800404399355300918827936121201098752 : Int) = (408241811111535176902880230301805149899242824446976228467948671155624931572082155229173880428366073908105916121781791673568232036248157652587890625 : Int) * 82383773730952822991987890110293792676992904678645254408066227929772504296194891050215161369877835265851532997184494167763072039666350122427051269991226534512577 * (5669428041782443517149184 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogP6) / ((1 : Rat) - (q11EdgeS000G015082P05LogY ^ 2))) = N3.frac (408241811111535176902880230301805149899242824446976228467948671155624931572082155229173880428366073908105916121781791673568232036248157652587890625) (81864873203072671403730825043874814182937484202795490994329730148786504904373160531534164380663335479745456029404370456770480800404399355300918827936121201098752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81864873203072671403730825043874814182937484202795490994329730148786504904373160531534164380663335479745456029404370456770480800404399355300918827936121201098752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40932436601536335701865412521937407091468742101397745497164865074393252452186580265767082190331667739872728014702185228385240400202199677650459413968060600549376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (408241811111535176902880230301805149899242824446976228467948671155624931572082155229173880428366073908105916121781791673568232036248157652587890625 : Int) * (40932436601536335701865412521937407091468742101397745497164865074393252452186580265767082190331667739872728014702185228385240400202199677650459413968060600549376 : Int) = (408241811111535176902880230301805149899242824446976228467948671155624931572082155229173880428366073908105916121781791673568232036248157652587890625 : Int) * 1 * 81864873203072671403730825043874814182937484202795490994329730148786504904373160531534164380663335479745456029404370456770480800404399355300918827936121201098752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogP6) / ((1 : Rat) - (q11EdgeS000G015082P05LogY ^ 2)))) = N3.frac (408241811111535176902880230301805149899242824446976228467948671155624931572082155229173880428366073908105916121781791673568232036248157652587890625) (40932436601536335701865412521937407091468742101397745497164865074393252452186580265767082190331667739872728014702185228385240400202199677650459413968060600549376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G015082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G015082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G015082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G015082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644539345761 : Int) * 1099511627776 - (1289078691521 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G015082P05LogUp - q11EdgeS000G015082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289078691521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289078691521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289078691521 : Int) = (1 : Int) * 1099511627776 * (1289078691521 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G015082P05LogUp - q11EdgeS000G015082P05LogDown) / q11EdgeS000G015082P05LogDown) = N3.frac (1) (1289078691521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40932436601536335701865412521937407091468742101397745497164865074393252452186580265767082190331667739872728014702185228385240400202199677650459413968060600549376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8421613348099629439670198126174428792870938617949462235346144566497790965063073330821613678930602062366990633293989279211749432555820120 : Int) * 40932436601536335701865412521937407091468742101397745497164865074393252452186580265767082190331667739872728014702185228385240400202199677650459413968060600549376 - (408241811111535176902880230301805149899242824446976228467948671155624931572082155229173880428366073908105916121781791673568232036248157652587890625 : Int) * 52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361) * (450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136 : Int) = (71618596309143564302777165622235288691044833571362620592376775280995037919123123788516468843283374582923650304484144010236511410524398144110062381553675796376245 : Int) * 52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361 * 40932436601536335701865412521937407091468742101397745497164865074393252452186580265767082190331667739872728014702185228385240400202199677650459413968060600549376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogP6) / ((1 : Rat) - (q11EdgeS000G015082P05LogY ^ 2))))) = N3.frac (71618596309143564302777165622235288691044833571362620592376775280995037919123123788516468843283374582923650304484144010236511410524398144110062381553675796376245) (450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G015082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (214699174221467825279483574743896235468938905294120407328039892110026253211046401464194252058815167016315464096891421085470983697044466235234762932609875968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((71618596309143564302777165622235288691044833571362620592376775280995037919123123788516468843283374582923650304484144010236511410524398144110062381553675796376245 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136) * (214699174221467825279483574743896235468938905294120407328039892110026253211046401464194252058815167016315464096891421085470983697044466235234762932609875968000000000000000000000 : Int) = (182968535218707748085642244861685011023615105404823140347351947313743176519279726663026954415958778932816910110847250876604815329897550755935803757448326817754375318902387156281 : Int) * 450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogP6) / ((1 : Rat) - (q11EdgeS000G015082P05LogY ^ 2))))) + ((q11EdgeS000G015082P05LogK : Rat) * L2.lo)) = N3.frac (182968535218707748085642244861685011023615105404823140347351947313743176519279726663026954415958778932816910110847250876604815329897550755935803757448326817754375318902387156281) (214699174221467825279483574743896235468938905294120407328039892110026253211046401464194252058815167016315464096891421085470983697044466235234762932609875968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40932436601536335701865412521937407091468742101397745497164865074393252452186580265767082190331667739872728014702185228385240400202199677650459413968060600549376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8421613348099629439670198126174428792870938617949462235346144566497790965063073330821613678930602062366990633293989279211749432555820120 : Int) * 40932436601536335701865412521937407091468742101397745497164865074393252452186580265767082190331667739872728014702185228385240400202199677650459413968060600549376 + (408241811111535176902880230301805149899242824446976228467948671155624931572082155229173880428366073908105916121781791673568232036248157652587890625 : Int) * 52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361) * (450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136 : Int) = (71618596309152545622621619396127152056111473284660403934514608758021332789888547537011054650698416408293074358110122340391190609941216645214859841022032729969995 : Int) * 52945588079150798237079232311028217819736393154803794170904217492966066982919271924497180909535327276618614673810927260697947679344510361 * 40932436601536335701865412521937407091468742101397745497164865074393252452186580265767082190331667739872728014702185228385240400202199677650459413968060600549376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogP6) / ((1 : Rat) - (q11EdgeS000G015082P05LogY ^ 2))))) = N3.frac (71618596309152545622621619396127152056111473284660403934514608758021332789888547537011054650698416408293074358110122340391190609941216645214859841022032729969995) (450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289078691521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((71618596309152545622621619396127152056111473284660403934514608758021332789888547537011054650698416408293074358110122340391190609941216645214859841022032729969995 : Int) * 1289078691521 + (1 : Int) * 450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136) * (450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136 : Int) = (71618596309501831361016407447911676483380571825207883842775801300117843328969395461843387957871044437606072397472273296662054441399212244191531226700309574292811 : Int) * 450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136 * 1289078691521 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogP6) / ((1 : Rat) - (q11EdgeS000G015082P05LogY ^ 2))))) + ((q11EdgeS000G015082P05LogUp - q11EdgeS000G015082P05LogDown) / q11EdgeS000G015082P05LogDown)) = N3.frac (71618596309501831361016407447911676483380571825207883842775801300117843328969395461843387957871044437606072397472273296662054441399212244191531226700309574292811) (450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G015082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214699174221467825279483574743896235468938905294120407328039892110026253211046401464194252058815167016315464096891421085470983697044466235234762932609875968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((71618596309501831361016407447911676483380571825207883842775801300117843328969395461843387957871044437606072397472273296662054441399212244191531226700309574292811 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136) * (214699174221467825279483574743896235468938905294120407328039892110026253211046401464194252058815167016315464096891421085470983697044466235234762932609875968000000000000000000000 : Int) = (182968535218878583131785537588341585027338372860680691315715319249701171271360207805617117118310216614780763945515304327935068472748683214428896527809682587088558560533727500999 : Int) * 450256802616899692720519537741311478006156163115375200468813515818325776974052382923437904093648345138600008161724037512237644402224196454155053553648666606043136 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogP6) / ((1 : Rat) - (q11EdgeS000G015082P05LogY ^ 2))))) + ((q11EdgeS000G015082P05LogUp - q11EdgeS000G015082P05LogDown) / q11EdgeS000G015082P05LogDown)) + ((q11EdgeS000G015082P05LogK : Rat) * L2.hi)) = N3.frac (182968535218878583131785537588341585027338372860680691315715319249701171271360207805617117118310216614780763945515304327935068472748683214428896527809682587088558560533727500999) (214699174221467825279483574743896235468938905294120407328039892110026253211046401464194252058815167016315464096891421085470983697044466235234762932609875968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (214699174221467825279483574743896235468938905294120407328039892110026253211046401464194252058815167016315464096891421085470983697044466235234762932609875968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937013534027 : Int) * 214699174221467825279483574743896235468938905294120407328039892110026253211046401464194252058815167016315464096891421085470983697044466235234762932609875968000000000000000000000 ≤ (182968535218707748085642244861685011023615105404823140347351947313743176519279726663026954415958778932816910110847250876604815329897550755935803757448326817754375318902387156281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175596928464779153984645400623759282362483749801634045245657149294008799695431861604168111792858799237466989635052561923797248933353760022584580338929740696402803854678012461056 rfl
  have hInt114 : (182968535218707748085642244861685011023615105404823140347351947313743176519279726663026954415958778932816910110847250876604815329897550755935803757448326817754375318902387156281 : Int) * 1099511627776 < ((937013534027 : Int)+1) * 214699174221467825279483574743896235468938905294120407328039892110026253211046401464194252058815167016315464096891421085470983697044466235234762932609875968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39102245756688671294838174120136953106455155492486362082382742816017453515614539860026140265956367778848474461838859161673734763690706212650182593680135271597196145321987538943 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogP6) / ((1 : Rat) - (q11EdgeS000G015082P05LogY ^ 2))))) + ((q11EdgeS000G015082P05LogK : Rat) * L2.lo))) = N3.frac (937013534027) 1099511627776 := root129_rdn_cert (937013534027 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (214699174221467825279483574743896235468938905294120407328039892110026253211046401464194252058815167016315464096891421085470983697044466235234762932609875968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937013534029 : Int)-1) * 214699174221467825279483574743896235468938905294120407328039892110026253211046401464194252058815167016315464096891421085470983697044466235234762932609875968000000000000000000000 < (182968535218878583131785537588341585027338372860680691315715319249701171271360207805617117118310216614780763945515304327935068472748683214428896527809682587088558560533727500999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148732873909511185535792934845038331928886935713609793878908493004857930130967613847086088243944758371162556435662566488714772319038481779941467073196464453938155972227156148223 rfl
  have hInt118 : (182968535218878583131785537588341585027338372860680691315715319249701171271360207805617117118310216614780763945515304327935068472748683214428896527809682587088558560533727500999 : Int) * 1099511627776 ≤ (937013534029 : Int) * 214699174221467825279483574743896235468938905294120407328039892110026253211046401464194252058815167016315464096891421085470983697044466235234762932609875968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65966300311956639743690639898857903540051969580510613449131399105168323080078787617108163814870408645152907661228854596756211378005984455293295859413411514061844027772843851776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogP6) / ((1 : Rat) - (q11EdgeS000G015082P05LogY ^ 2))))) + ((q11EdgeS000G015082P05LogUp - q11EdgeS000G015082P05LogDown) / q11EdgeS000G015082P05LogDown)) + ((q11EdgeS000G015082P05LogK : Rat) * L2.hi))) = N3.frac (937013534029) 1099511627776 := root129_rup_cert (937013534029 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G015082P05LogPositive.lo = N3.frac (937013534027) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G015082P05LogPositive.hi = N3.frac (937013534029) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937013534027 : Int) * 1099511627776 = (937013534027 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogP6) / ((1 : Rat) - (q11EdgeS000G015082P05LogY ^ 2))))) + ((q11EdgeS000G015082P05LogK : Rat) * L2.lo))) = q11EdgeS000G015082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937013534029 : Int) * 1099511627776 = (937013534029 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G015082P05LogY * q11EdgeS000G015082P05LogP6) / ((1 : Rat) - (q11EdgeS000G015082P05LogY ^ 2))))) + ((q11EdgeS000G015082P05LogUp - q11EdgeS000G015082P05LogDown) / q11EdgeS000G015082P05LogDown)) + ((q11EdgeS000G015082P05LogK : Rat) * L2.hi))) = q11EdgeS000G015082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G015082P05LogValue : QI := ⟨((937013534027 : Rat) / 1099511627776), ((937013534029 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G015082P05LogValue_exact : logI q11EdgeS000G015082P05LogArgument = q11EdgeS000G015082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082P05LogArgument q11EdgeS000G015082P05LogK q11EdgeS000G015082P05LogPositive q11EdgeS000G015082P05LogValue q11EdgeS000G015082P05LogK_exact q11EdgeS000G015082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P05LogArgument = N3.frac (14659271187580572951860552194492317572803529) (6251766952426759023310427590018614006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6251766952426759023310427590018614006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6251766952426759023310427590018614006249999 rfl
  have hInt7 : (0 : Int) * 6251766952426759023310427590018614006250000 < (14659271187580572951860552194492317572803529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14659271187580572951860552194492317572803528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P05LogPositive.lo = N3.frac (937013534027) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G015082P05LogPositive.hi = N3.frac (937013534029) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G015082P05LogValue.lo = N3.frac (937013534027) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G015082P05LogValue.hi = N3.frac (937013534029) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (937013534027 : Int) * 1099511627776 = (937013534027 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G015082P05LogPositive.lo = q11EdgeS000G015082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (937013534029 : Int) * 1099511627776 = (937013534029 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G015082P05LogPositive.hi = q11EdgeS000G015082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082P05AtanMagnitude : Rat := ((3828137729677184944477 : Rat) / 68064015475000000000)
def q11EdgeS000G015082P05AtanReduced : Rat := ((68064015475000000000 : Rat) / 3828137729677184944477)
def q11EdgeS000G015082P05AtanRatio : Rat := ((68064015475000000000 : Rat) / 3828137729677184944477)
def q11EdgeS000G015082P05AtanDown : Rat := ((4887309557 : Rat) / 274877906944)
def q11EdgeS000G015082P05AtanUp : Rat := ((19549238229 : Rat) / 1099511627776)
def q11EdgeS000G015082P05AtanIndex : Nat := 0
theorem q11EdgeS000G015082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082P05AtanArgument = q11EdgeS000G015082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082P05AtanArgument = N3.frac (3828137729677184944477) (68064015475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (68064015475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68064015474999999999 rfl
  have hInt5 : (0 : Int) * 68064015475000000000 ≤ (3828137729677184944477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828137729677184944477 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082P05AtanMagnitude = N3.frac (3828137729677184944477) (68064015475000000000) := rfl
  have hInt8 : (68064015475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68064015475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828137729677184944477 : Int) * 68064015475000000000 = (3828137729677184944477 : Int) * 68064015475000000000 := rfl
  have hBridge11 : q11EdgeS000G015082P05AtanArgument = q11EdgeS000G015082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082P05AtanMagnitude = q11EdgeS000G015082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G015082P05AtanMagnitude = N3.frac (3828137729677184944477) (68064015475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (68064015475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68064015474999999999 rfl
  have hInt5 : (1 : Int) * 68064015475000000000 < (3828137729677184944477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3760073714202184944476 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68064015475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3828137729677184944477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828137729677184944477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 68064015475000000000 * (3828137729677184944477 : Int) = (68064015475000000000 : Int) * 1 * (3828137729677184944477 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082P05AtanMagnitude) = N3.frac (68064015475000000000) (3828137729677184944477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082P05AtanReduced = N3.frac (68064015475000000000) (3828137729677184944477) := rfl
  have hInt14 : (3828137729677184944477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3828137729677184944477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (68064015475000000000 : Int) * 3828137729677184944477 = (68064015475000000000 : Int) * 3828137729677184944477 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082P05AtanMagnitude) = q11EdgeS000G015082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082P05AtanIndex_exact : atIdx q11EdgeS000G015082P05AtanReduced = q11EdgeS000G015082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G015082P05AtanReduced = N3.frac (68064015475000000000) (3828137729677184944477) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3828137729677184944477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3828137729677184944476 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (68064015475000000000 : Int) * 8 < (1 : Int) * 3828137729677184944477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3283625605877184944476 rfl
  have hBridge13 : q11EdgeS000G015082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082P05AtanIndex]
theorem q11EdgeS000G015082P05AtanRatio_exact : (q11EdgeS000G015082P05AtanReduced - (q11EdgeS000G015082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082P05AtanReduced * ((q11EdgeS000G015082P05AtanIndex : Rat) / 4)) = q11EdgeS000G015082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G015082P05AtanReduced = N3.frac (68064015475000000000) (3828137729677184944477) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3828137729677184944477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3828137729677184944477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((68064015475000000000 : Int) * 1 - (0 : Int) * 3828137729677184944477) * (3828137729677184944477 : Int) = (68064015475000000000 : Int) * 3828137729677184944477 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082P05AtanReduced - ((q11EdgeS000G015082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (68064015475000000000) (3828137729677184944477) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3828137729677184944477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68064015475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3828137729677184944477 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082P05AtanReduced * ((q11EdgeS000G015082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082P05AtanReduced * ((q11EdgeS000G015082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3828137729677184944477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3828137729677184944477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68064015475000000000 : Int) * 1 * (3828137729677184944477 : Int) = (68064015475000000000 : Int) * 3828137729677184944477 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P05AtanReduced - ((q11EdgeS000G015082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P05AtanReduced * ((q11EdgeS000G015082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (68064015475000000000) (3828137729677184944477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082P05AtanRatio = N3.frac (68064015475000000000) (3828137729677184944477) := rfl
  have hInt35 : (3828137729677184944477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3828137729677184944477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (68064015475000000000 : Int) * 3828137729677184944477 = (68064015475000000000 : Int) * 3828137729677184944477 := rfl
  have hBridge38 : ((q11EdgeS000G015082P05AtanReduced - ((q11EdgeS000G015082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P05AtanReduced * ((q11EdgeS000G015082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082P05AtanDown_exact : rdn q11EdgeS000G015082P05AtanRatio = q11EdgeS000G015082P05AtanDown := by
  have hBridge1 : q11EdgeS000G015082P05AtanRatio = N3.frac (68064015475000000000) (3828137729677184944477) := rfl
  have hInt2 : 0 < (3828137729677184944477 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19549238228 : Int) * 3828137729677184944477 ≤ (68064015475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 833749817604174133244 rfl
  have hInt4 : (68064015475000000000 : Int) * 1099511627776 < ((19549238228 : Int)+1) * 3828137729677184944477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2994387912073010811232 rfl
  have hBridge5 : (rdn q11EdgeS000G015082P05AtanRatio) = N3.frac (19549238228) 1099511627776 := root129_rdn_cert (19549238228 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19549238228 : Int) * 274877906944 = (4887309557 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082P05AtanRatio) = q11EdgeS000G015082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082P05AtanUp_exact : rup q11EdgeS000G015082P05AtanRatio = q11EdgeS000G015082P05AtanUp := by
  have hBridge1 : q11EdgeS000G015082P05AtanRatio = N3.frac (68064015475000000000) (3828137729677184944477) := rfl
  have hInt2 : 0 < (3828137729677184944477 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19549238229 : Int)-1) * 3828137729677184944477 < (68064015475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 833749817604174133243 rfl
  have hInt4 : (68064015475000000000 : Int) * 1099511627776 ≤ (19549238229 : Int) * 3828137729677184944477 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2994387912073010811233 rfl
  have hBridge5 : (rup q11EdgeS000G015082P05AtanRatio) = N3.frac (19549238229) 1099511627776 := root129_rup_cert (19549238229 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P05AtanUp = N3.frac (19549238229) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19549238229 : Int) * 1099511627776 = (19549238229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082P05AtanRatio) = q11EdgeS000G015082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082P05AtanH0 : Rat := ((8532097970414528625414416527700926333739908846008550527076814369563345640513251621272284284417600387448567533000619773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G015082P05AtanH1 : Rat := ((37637286228834597650963944953491393194008865740802141600090409664348007441248729184621512558683 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G015082P05AtanH2 : Rat := ((298864405165841597528775792517837996775828481495473540124284288762221453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G015082P05AtanH3 : Rat := ((565051155764178985913766156109141185706125946639 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G015082P05AtanH4 : Rat := ((830921528832704065784255 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G015082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P05AtanP1 : Rat := ((23885794705943536249 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G015082P05AtanP2 : Rat := ((570531188734480263306569783743176990001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G015082P05AtanP3 : Rat := ((13627590847449721181971112896850585218453502141193654046249 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G015082P05AtanP4 : Rat := ((325505837318779138913161391034683789876137854823304007188711518032946453980001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G015082P05AtanP5 : Rat := ((7774965605782612710087814894776258775201273950589368851660294333933370326891936217300846264556249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G015082P05AtanP6 : Rat := ((185711232305495409935465368204562875338835895537248722389639893285780190314954974860565804424775970927846609830970001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G015082P05AtanH6_exact : hsum (-q11EdgeS000G015082P05AtanDown ^ 2) 6 0 = q11EdgeS000G015082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge8 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (-23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082P05AtanH5_exact : hsum (-q11EdgeS000G015082P05AtanDown ^ 2) 5 1 = q11EdgeS000G015082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge8 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (-23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-23885794705943536249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH6)) = q11EdgeS000G015082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P05AtanDown ^ 2) 5 0 q11EdgeS000G015082P05AtanH6 q11EdgeS000G015082P05AtanH5 q11EdgeS000G015082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4df29a8e7096fa23 : q11EdgeS000G015082P05AtanH4 = N3.frac (830921528832704065784255) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanH4_exact : hsum (-q11EdgeS000G015082P05AtanDown ^ 2) 4 2 = q11EdgeS000G015082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge8 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (-23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P05AtanH4 = N3.frac (830921528832704065784255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4df29a8e7096fa23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23885794705943536249 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-23885794705943536249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH5) = N3.frac (-23885794705943536249) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-23885794705943536249 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830921528832704065784255 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH5)) = N3.frac (830921528832704065784255) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830921528832704065784255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830921528832704065784255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH5)) = q11EdgeS000G015082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P05AtanDown ^ 2) 4 1 q11EdgeS000G015082P05AtanH5 q11EdgeS000G015082P05AtanH4 q11EdgeS000G015082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_89dd2cb37f4a0e61 : q11EdgeS000G015082P05AtanH3 = N3.frac (565051155764178985913766156109141185706125946639) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanH3_exact : hsum (-q11EdgeS000G015082P05AtanDown ^ 2) 3 3 = q11EdgeS000G015082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge8 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (-23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P05AtanH3 = N3.frac (565051155764178985913766156109141185706125946639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_89dd2cb37f4a0e61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P05AtanH4 = N3.frac (830921528832704065784255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4df29a8e7096fa23
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-23885794705943536249 : Int) * (830921528832704065784255 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-19847221054446712187869684694126900205959495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH4) = N3.frac (-19847221054446712187869684694126900205959495) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-19847221054446712187869684694126900205959495 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565051155764178985913766156109141185706125946639 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH4)) = N3.frac (565051155764178985913766156109141185706125946639) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565051155764178985913766156109141185706125946639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565051155764178985913766156109141185706125946639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH4)) = q11EdgeS000G015082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P05AtanDown ^ 2) 3 2 q11EdgeS000G015082P05AtanH4 q11EdgeS000G015082P05AtanH3 q11EdgeS000G015082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d79a1a66f5079bce : q11EdgeS000G015082P05AtanH2 = N3.frac (298864405165841597528775792517837996775828481495473540124284288762221453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanH2_exact : hsum (-q11EdgeS000G015082P05AtanDown ^ 2) 2 4 = q11EdgeS000G015082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge8 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (-23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P05AtanH2 = N3.frac (298864405165841597528775792517837996775828481495473540124284288762221453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d79a1a66f5079bce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P05AtanH3 = N3.frac (565051155764178985913766156109141185706125946639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_89dd2cb37f4a0e61
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23885794705943536249 : Int) * (565051155764178985913766156109141185706125946639 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-13496695904939302898414153407133626692035172331265509238508336217111 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH3) = N3.frac (-13496695904939302898414153407133626692035172331265509238508336217111) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-13496695904939302898414153407133626692035172331265509238508336217111 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298864405165841597528775792517837996775828481495473540124284288762221453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH3)) = N3.frac (298864405165841597528775792517837996775828481495473540124284288762221453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298864405165841597528775792517837996775828481495473540124284288762221453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298864405165841597528775792517837996775828481495473540124284288762221453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH3)) = q11EdgeS000G015082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P05AtanDown ^ 2) 2 3 q11EdgeS000G015082P05AtanH3 q11EdgeS000G015082P05AtanH2 q11EdgeS000G015082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6ba3dce3f5a6d890 : q11EdgeS000G015082P05AtanH1 = N3.frac (37637286228834597650963944953491393194008865740802141600090409664348007441248729184621512558683) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanH1_exact : hsum (-q11EdgeS000G015082P05AtanDown ^ 2) 1 5 = q11EdgeS000G015082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge8 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (-23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P05AtanH1 = N3.frac (37637286228834597650963944953491393194008865740802141600090409664348007441248729184621512558683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6ba3dce3f5a6d890
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P05AtanH2 = N3.frac (298864405165841597528775792517837996775828481495473540124284288762221453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d79a1a66f5079bce
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23885794705943536249 : Int) * (298864405165841597528775792517837996775828481495473540124284288762221453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-7138613826705223276931368313915222222270174144360311665465839720958978377733145647670949797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH2) = N3.frac (-7138613826705223276931368313915222222270174144360311665465839720958978377733145647670949797) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-7138613826705223276931368313915222222270174144360311665465839720958978377733145647670949797 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37637286228834597650963944953491393194008865740802141600090409664348007441248729184621512558683 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH2)) = N3.frac (37637286228834597650963944953491393194008865740802141600090409664348007441248729184621512558683) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37637286228834597650963944953491393194008865740802141600090409664348007441248729184621512558683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37637286228834597650963944953491393194008865740802141600090409664348007441248729184621512558683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH2)) = q11EdgeS000G015082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P05AtanDown ^ 2) 1 4 q11EdgeS000G015082P05AtanH2 q11EdgeS000G015082P05AtanH1 q11EdgeS000G015082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fdfe64ec4fa766db : q11EdgeS000G015082P05AtanH0 = N3.frac (8532097970414528625414416527700926333739908846008550527076814369563345640513251621272284284417600387448567533000619773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanH0_exact : hsum (-q11EdgeS000G015082P05AtanDown ^ 2) 0 6 = q11EdgeS000G015082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge8 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (-23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P05AtanH0 = N3.frac (8532097970414528625414416527700926333739908846008550527076814369563345640513251621272284284417600387448567533000619773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fdfe64ec4fa766db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P05AtanH1 = N3.frac (37637286228834597650963944953491393194008865740802141600090409664348007441248729184621512558683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6ba3dce3f5a6d890
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23885794705943536249 : Int) * (37637286228834597650963944953491393194008865740802141600090409664348007441248729184621512558683 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-898996492150778994763093986425030922672189751622766950737920793618480626613051762117751405914156013617841150200067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH1) = N3.frac (-898996492150778994763093986425030922672189751622766950737920793618480626613051762117751405914156013617841150200067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-898996492150778994763093986425030922672189751622766950737920793618480626613051762117751405914156013617841150200067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532097970414528625414416527700926333739908846008550527076814369563345640513251621272284284417600387448567533000619773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH1)) = N3.frac (8532097970414528625414416527700926333739908846008550527076814369563345640513251621272284284417600387448567533000619773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532097970414528625414416527700926333739908846008550527076814369563345640513251621272284284417600387448567533000619773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532097970414528625414416527700926333739908846008550527076814369563345640513251621272284284417600387448567533000619773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P05AtanDown ^ 2)) * q11EdgeS000G015082P05AtanH1)) = q11EdgeS000G015082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P05AtanDown ^ 2) 0 5 q11EdgeS000G015082P05AtanH1 q11EdgeS000G015082P05AtanH0 q11EdgeS000G015082P05AtanH1_exact hBridge33
theorem q11EdgeS000G015082P05AtanP0_exact : (q11EdgeS000G015082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G015082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_55561c30cbc7e044 : q11EdgeS000G015082P05AtanP1 = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanP1_exact : (q11EdgeS000G015082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G015082P05AtanP1 = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_55561c30cbc7e044
  have hBridge2 : q11EdgeS000G015082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge10 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23885794705943536249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P05AtanP0 * (q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23885794705943536249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (23885794705943536249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P05AtanP0 * (q11EdgeS000G015082P05AtanDown ^ 2)) = q11EdgeS000G015082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P05AtanDown ^ 2) 0 q11EdgeS000G015082P05AtanP0 q11EdgeS000G015082P05AtanP1 q11EdgeS000G015082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eb67655c0882cc09 : q11EdgeS000G015082P05AtanP2 = N3.frac (570531188734480263306569783743176990001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanP2_exact : (q11EdgeS000G015082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G015082P05AtanP2 = N3.frac (570531188734480263306569783743176990001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eb67655c0882cc09
  have hBridge2 : q11EdgeS000G015082P05AtanP1 = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_55561c30cbc7e044
  have hBridge3 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge10 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23885794705943536249 : Int) * (23885794705943536249 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (570531188734480263306569783743176990001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P05AtanP1 * (q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (570531188734480263306569783743176990001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (570531188734480263306569783743176990001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (570531188734480263306569783743176990001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P05AtanP1 * (q11EdgeS000G015082P05AtanDown ^ 2)) = q11EdgeS000G015082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P05AtanDown ^ 2) 1 q11EdgeS000G015082P05AtanP1 q11EdgeS000G015082P05AtanP2 q11EdgeS000G015082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bc18793be5fec79f : q11EdgeS000G015082P05AtanP3 = N3.frac (13627590847449721181971112896850585218453502141193654046249) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanP3_exact : (q11EdgeS000G015082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G015082P05AtanP3 = N3.frac (13627590847449721181971112896850585218453502141193654046249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bc18793be5fec79f
  have hBridge2 : q11EdgeS000G015082P05AtanP2 = N3.frac (570531188734480263306569783743176990001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_eb67655c0882cc09
  have hBridge3 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge10 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (570531188734480263306569783743176990001 : Int) * (23885794705943536249 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (13627590847449721181971112896850585218453502141193654046249 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P05AtanP2 * (q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (13627590847449721181971112896850585218453502141193654046249) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13627590847449721181971112896850585218453502141193654046249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (13627590847449721181971112896850585218453502141193654046249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P05AtanP2 * (q11EdgeS000G015082P05AtanDown ^ 2)) = q11EdgeS000G015082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P05AtanDown ^ 2) 2 q11EdgeS000G015082P05AtanP2 q11EdgeS000G015082P05AtanP3 q11EdgeS000G015082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e5b239cb4a7a492 : q11EdgeS000G015082P05AtanP4 = N3.frac (325505837318779138913161391034683789876137854823304007188711518032946453980001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanP4_exact : (q11EdgeS000G015082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G015082P05AtanP4 = N3.frac (325505837318779138913161391034683789876137854823304007188711518032946453980001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4e5b239cb4a7a492
  have hBridge2 : q11EdgeS000G015082P05AtanP3 = N3.frac (13627590847449721181971112896850585218453502141193654046249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bc18793be5fec79f
  have hBridge3 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge10 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13627590847449721181971112896850585218453502141193654046249 : Int) * (23885794705943536249 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (325505837318779138913161391034683789876137854823304007188711518032946453980001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P05AtanP3 * (q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (325505837318779138913161391034683789876137854823304007188711518032946453980001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325505837318779138913161391034683789876137854823304007188711518032946453980001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (325505837318779138913161391034683789876137854823304007188711518032946453980001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P05AtanP3 * (q11EdgeS000G015082P05AtanDown ^ 2)) = q11EdgeS000G015082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P05AtanDown ^ 2) 3 q11EdgeS000G015082P05AtanP3 q11EdgeS000G015082P05AtanP4 q11EdgeS000G015082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b93ddffd521476b6 : q11EdgeS000G015082P05AtanP5 = N3.frac (7774965605782612710087814894776258775201273950589368851660294333933370326891936217300846264556249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanP5_exact : (q11EdgeS000G015082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G015082P05AtanP5 = N3.frac (7774965605782612710087814894776258775201273950589368851660294333933370326891936217300846264556249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b93ddffd521476b6
  have hBridge2 : q11EdgeS000G015082P05AtanP4 = N3.frac (325505837318779138913161391034683789876137854823304007188711518032946453980001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4e5b239cb4a7a492
  have hBridge3 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge10 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325505837318779138913161391034683789876137854823304007188711518032946453980001 : Int) * (23885794705943536249 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (7774965605782612710087814894776258775201273950589368851660294333933370326891936217300846264556249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P05AtanP4 * (q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (7774965605782612710087814894776258775201273950589368851660294333933370326891936217300846264556249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7774965605782612710087814894776258775201273950589368851660294333933370326891936217300846264556249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (7774965605782612710087814894776258775201273950589368851660294333933370326891936217300846264556249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P05AtanP4 * (q11EdgeS000G015082P05AtanDown ^ 2)) = q11EdgeS000G015082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P05AtanDown ^ 2) 4 q11EdgeS000G015082P05AtanP4 q11EdgeS000G015082P05AtanP5 q11EdgeS000G015082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d3daf98708a16c5d : q11EdgeS000G015082P05AtanP6 = N3.frac (185711232305495409935465368204562875338835895537248722389639893285780190314954974860565804424775970927846609830970001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanP6_exact : (q11EdgeS000G015082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G015082P05AtanP6 = N3.frac (185711232305495409935465368204562875338835895537248722389639893285780190314954974860565804424775970927846609830970001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d3daf98708a16c5d
  have hBridge2 : q11EdgeS000G015082P05AtanP5 = N3.frac (7774965605782612710087814894776258775201273950589368851660294333933370326891936217300846264556249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b93ddffd521476b6
  have hBridge3 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4887309557 : Int) * (4887309557 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23885794705943536249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P05AtanDown ^ 2) = (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanDown) := pow_two q11EdgeS000G015082P05AtanDown
  have hBridge10 : (q11EdgeS000G015082P05AtanDown ^ 2) = N3.frac (23885794705943536249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7774965605782612710087814894776258775201273950589368851660294333933370326891936217300846264556249 : Int) * (23885794705943536249 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (185711232305495409935465368204562875338835895537248722389639893285780190314954974860565804424775970927846609830970001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P05AtanP5 * (q11EdgeS000G015082P05AtanDown ^ 2)) = N3.frac (185711232305495409935465368204562875338835895537248722389639893285780190314954974860565804424775970927846609830970001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185711232305495409935465368204562875338835895537248722389639893285780190314954974860565804424775970927846609830970001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (185711232305495409935465368204562875338835895537248722389639893285780190314954974860565804424775970927846609830970001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P05AtanP5 * (q11EdgeS000G015082P05AtanDown ^ 2)) = q11EdgeS000G015082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P05AtanDown ^ 2) 5 q11EdgeS000G015082P05AtanP5 q11EdgeS000G015082P05AtanP6 q11EdgeS000G015082P05AtanP5_exact hBridge19
def q11EdgeS000G015082P05AtanSeries : QI := ⟨((3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911 : Rat) / (3465 * 2 ^ 494)), ((3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS000G015082P05AtanShifted : QI := ⟨((3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911 : Rat) / (3465 * 2 ^ 494)), ((3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS000G015082P05AtanPositive : QI := ⟨((5249618513146680239203872255931533004376584553258217426801192066665560811556741265936188589280821853163510146667306923260628425273065409343595637984914709270799370851 : Rat) / (66089630126953125 * 2 ^ 494)), ((5249618513149754575377623985641967230333714096976673453589017342964782412663607107474116095427473090066210162303111703837733607895621230428944445512575610946813113757 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS000G015082P05AtanValue : QI := ⟨((1707561647565 : Rat) / 1099511627776), ((1707561647567 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9ae6b873129dcd46 : q11EdgeS000G015082P05AtanSeries.lo = N3.frac (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1502a2891c40c3f0 : q11EdgeS000G015082P05AtanSeries.hi = N3.frac (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanSeries_exact : atser q11EdgeS000G015082P05AtanRatio = q11EdgeS000G015082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082P05AtanRatio q11EdgeS000G015082P05AtanDown q11EdgeS000G015082P05AtanUp q11EdgeS000G015082P05AtanH0 q11EdgeS000G015082P05AtanP6 q11EdgeS000G015082P05AtanSeries
    q11EdgeS000G015082P05AtanDown_exact q11EdgeS000G015082P05AtanUp_exact q11EdgeS000G015082P05AtanH0_exact q11EdgeS000G015082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P05AtanDown = N3.frac (4887309557) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G015082P05AtanUp = N3.frac (19549238229) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082P05AtanH0 = N3.frac (8532097970414528625414416527700926333739908846008550527076814369563345640513251621272284284417600387448567533000619773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fdfe64ec4fa766db
  have hBridge7 : q11EdgeS000G015082P05AtanP6 = N3.frac (185711232305495409935465368204562875338835895537248722389639893285780190314954974860565804424775970927846609830970001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d3daf98708a16c5d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (4887309557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4887309557 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4887309557 : Int) * (8532097970414528625414416527700926333739908846008550527076814369563345640513251621272284284417600387448567533000619773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (41699003952067229002637950981411492508640028055406430294699902141481869065774701033789779482455044552584286949993841903506070561 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanH0) = N3.frac (41699003952067229002637950981411492508640028055406430294699902141481869065774701033789779482455044552584286949993841903506070561) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4887309557 : Int) * (185711232305495409935465368204562875338835895537248722389639893285780190314954974860565804424775970927846609830970001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (907628280488894860597232647268684071650892285513849330420926928244053656327558288660737998392600490299618893656949840467599557 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanP6) = N3.frac (907628280488894860597232647268684071650892285513849330420926928244053656327558288660737998392600490299618893656949840467599557) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (907628280488894860597232647268684071650892285513849330420926928244053656327558288660737998392600490299618893656949840467599557 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (69817560037607296969017895943744928588530175808757640801609763711081050486735252973902922953276960792278376435149987728276889 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanP6) / (13 : Rat)) = N3.frac (69817560037607296969017895943744928588530175808757640801609763711081050486735252973902922953276960792278376435149987728276889) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((41699003952067229002637950981411492508640028055406430294699902141481869065774701033789779482455044552584286949993841903506070561 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (69817560037607296969017895943744928588530175808757640801609763711081050486735252973902922953276960792278376435149987728276889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanH0) - ((q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanP6) / (13 : Rat))) = N3.frac (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((41699003952067229002637950981411492508640028055406430294699902141481869065774701033789779482455044552584286949993841903506070561 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (69817560037607296969017895943744928588530175808757640801609763711081050486735252973902922953276960792278376435149987728276889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (3150687658116658496887947569089278902905516594509885486346256225433270544280519811036934668998938687438771480430693777392398438315978395453944073075681 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanH0) + ((q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanP6) / (13 : Rat))) = N3.frac (3150687658116658496887947569089278902905516594509885486346256225433270544280519811036934668998938687438771480430693777392398438315978395453944073075681) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19549238229 : Int) * 274877906944 - (4887309557 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G015082P05AtanUp - q11EdgeS000G015082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((3150687658116658496887947569089278902905516594509885486346256225433270544280519811036934668998938687438771480430693777392398438315978395453944073075681 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanH0) + ((q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P05AtanUp - q11EdgeS000G015082P05AtanDown)) = N3.frac (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082P05AtanSeries.lo = N3.frac (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ae6b873129dcd46
  have hBridge52 : q11EdgeS000G015082P05AtanSeries.hi = N3.frac (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1502a2891c40c3f0
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanH0) - ((q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanP6) / (13 : Rat))) = q11EdgeS000G015082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanH0) + ((q11EdgeS000G015082P05AtanDown * q11EdgeS000G015082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P05AtanUp - q11EdgeS000G015082P05AtanDown)) = q11EdgeS000G015082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0d253f2ffed1bbe3 : q11EdgeS000G015082P05AtanShifted.lo = N3.frac (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84ea426199d42dfe : q11EdgeS000G015082P05AtanShifted.hi = N3.frac (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanShifted_exact : atanS q11EdgeS000G015082P05AtanReduced = q11EdgeS000G015082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082P05AtanReduced q11EdgeS000G015082P05AtanRatio q11EdgeS000G015082P05AtanIndex q11EdgeS000G015082P05AtanSeries q11EdgeS000G015082P05AtanShifted
    q11EdgeS000G015082P05AtanIndex_exact q11EdgeS000G015082P05AtanRatio_exact q11EdgeS000G015082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P05AtanSeries.lo = N3.frac (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ae6b873129dcd46
  have hBridge5 : q11EdgeS000G015082P05AtanSeries.hi = N3.frac (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1502a2891c40c3f0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082P05AtanSeries.lo) = N3.frac (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082P05AtanSeries.hi) = N3.frac (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082P05AtanShifted.lo = N3.frac (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d253f2ffed1bbe3
  have hBridge17 : q11EdgeS000G015082P05AtanShifted.hi = N3.frac (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_84ea426199d42dfe
  have hInt18 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082P05AtanSeries.lo) = q11EdgeS000G015082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082P05AtanSeries.hi) = q11EdgeS000G015082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5a49f6298d0bbec4 : q11EdgeS000G015082P05AtanPositive.lo = N3.frac (5249618513146680239203872255931533004376584553258217426801192066665560811556741265936188589280821853163510146667306923260628425273065409343595637984914709270799370851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4941a6b620925774 : q11EdgeS000G015082P05AtanPositive.hi = N3.frac (5249618513149754575377623985641967230333714096976673453589017342964782412663607107474116095427473090066210162303111703837733607895621230428944445512575610946813113757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G015082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P05AtanPositive_exact : atanP q11EdgeS000G015082P05AtanMagnitude = q11EdgeS000G015082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082P05AtanMagnitude q11EdgeS000G015082P05AtanReduced q11EdgeS000G015082P05AtanShifted q11EdgeS000G015082P05AtanPositive
    q11EdgeS000G015082P05AtanReduced_exact q11EdgeS000G015082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P05AtanMagnitude = N3.frac (3828137729677184944477) (68064015475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (68064015475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68064015474999999999 rfl
  have hInt7 : (1 : Int) * 68064015475000000000 < (3828137729677184944477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3760073714202184944476 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082P05AtanShifted.lo = N3.frac (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d253f2ffed1bbe3
  have hBridge24 : q11EdgeS000G015082P05AtanShifted.hi = N3.frac (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_84ea426199d42dfe
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (3150687658277842252387741353137496950542760480048148994492275878481293810850818379568961792475754814845055688729448474183804025934519028711105659190241 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5249618513146680239203872255931533004376584553258217426801192066665560811556741265936188589280821853163510146667306923260628425273065409343595637984914709270799370851 : Int) * 100000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P05AtanShifted.hi) = N3.frac (5249618513146680239203872255931533004376584553258217426801192066665560811556741265936188589280821853163510146667306923260628425273065409343595637984914709270799370851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (3150687658116658496887463733398218284337521300490995333991137711314915853829764655374416877319065612135662333174627568054107949167282806038987114234911 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5249618513149754575377623985641967230333714096976673453589017342964782412663607107474116095427473090066210162303111703837733607895621230428944445512575610946813113757 : Int) * 200000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P05AtanShifted.lo) = N3.frac (5249618513149754575377623985641967230333714096976673453589017342964782412663607107474116095427473090066210162303111703837733607895621230428944445512575610946813113757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082P05AtanPositive.lo = N3.frac (5249618513146680239203872255931533004376584553258217426801192066665560811556741265936188589280821853163510146667306923260628425273065409343595637984914709270799370851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a49f6298d0bbec4
  have hBridge46 : q11EdgeS000G015082P05AtanPositive.hi = N3.frac (5249618513149754575377623985641967230333714096976673453589017342964782412663607107474116095427473090066210162303111703837733607895621230428944445512575610946813113757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4941a6b620925774
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5249618513146680239203872255931533004376584553258217426801192066665560811556741265936188589280821853163510146667306923260628425273065409343595637984914709270799370851 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5249618513146680239203872255931533004376584553258217426801192066665560811556741265936188589280821853163510146667306923260628425273065409343595637984914709270799370851 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P05AtanShifted.hi) = q11EdgeS000G015082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5249618513149754575377623985641967230333714096976673453589017342964782412663607107474116095427473090066210162303111703837733607895621230428944445512575610946813113757 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5249618513149754575377623985641967230333714096976673453589017342964782412663607107474116095427473090066210162303111703837733607895621230428944445512575610946813113757 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P05AtanShifted.lo) = q11EdgeS000G015082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082P05AtanValue_exact : atanI q11EdgeS000G015082P05AtanArgument = q11EdgeS000G015082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082P05AtanArgument q11EdgeS000G015082P05AtanMagnitude q11EdgeS000G015082P05AtanPositive q11EdgeS000G015082P05AtanValue
    q11EdgeS000G015082P05AtanMagnitude_exact q11EdgeS000G015082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P05AtanArgument = N3.frac (3828137729677184944477) (68064015475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (68064015475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68064015474999999999 rfl
  have hInt7 : (0 : Int) * 68064015475000000000 ≤ (3828137729677184944477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828137729677184944477 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P05AtanPositive.lo = N3.frac (5249618513146680239203872255931533004376584553258217426801192066665560811556741265936188589280821853163510146667306923260628425273065409343595637984914709270799370851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a49f6298d0bbec4
  have hBridge10 : q11EdgeS000G015082P05AtanPositive.hi = N3.frac (5249618513149754575377623985641967230333714096976673453589017342964782412663607107474116095427473090066210162303111703837733607895621230428944445512575610946813113757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4941a6b620925774
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1707561647565 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (5249618513146680239203872255931533004376584553258217426801192066665560811556741265936188589280821853163510146667306923260628425273065409343595637984914709270799370851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2572471879355919886468155900838562379707186585997001224369347765191899614814545436973254162531221224582952091587751286338411030103857293942509994862414229099696357376 rfl
  have hInt13 : (5249618513146680239203872255931533004376584553258217426801192066665560811556741265936188589280821853163510146667306923260628425273065409343595637984914709270799370851 : Int) * 1099511627776 < ((1707561647565 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 807796472783115451574729849546850510736217340357412849920333130152448221126232023563264789692216175438548007267146822515566231061372052490707336337585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS000G015082P05AtanPositive.lo) = N3.frac (1707561647565) 1099511627776 := root129_rdn_cert (1707561647565 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1707561647567 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (5249618513149754575377623985641967230333714096976673453589017342964782412663607107474116095427473090066210162303111703837733607895621230428944445512575610946813113757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2572471897949288447240387064359245695643524526601817272913762744598576537892515501225482068559278545705817872828281200776533223914718336988252811208171266622128914431 rfl
  have hInt17 : (5249618513149754575377623985641967230333714096976673453589017342964782412663607107474116095427473090066210162303111703837733607895621230428944445512575610946813113757 : Int) * 1099511627776 ≤ (1707561647567 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 807796454189746890802498686026167194799879399752596801375918150745771298048261959311036883664158854315682226026616908077444037250511009444964519991828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS000G015082P05AtanPositive.hi) = N3.frac (1707561647567) 1099511627776 := root129_rup_cert (1707561647567 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082P05AtanValue.lo = N3.frac (1707561647565) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G015082P05AtanValue.hi = N3.frac (1707561647567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707561647565 : Int) * 1099511627776 = (1707561647565 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082P05AtanPositive.lo) = q11EdgeS000G015082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707561647567 : Int) * 1099511627776 = (1707561647567 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082P05AtanPositive.hi) = q11EdgeS000G015082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082P05 : EV := ⟨⟨((-459805010845 : Rat) / 549755813888), ((-114951252711 : Rat) / 137438953472)⟩, ⟨((937013534027 : Rat) / 2199023255552), ((937013534029 : Rat) / 2199023255552)⟩, ⟨((1707561647565 : Rat) / 1099511627776), ((1707561647567 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G015082P05AtU_exact : edge q11EdgeS000G015082P05U q11EdgeS000G015082Y = q11EdgeS000G015082P05 := by
  refine q11Edge082_exact q11EdgeS000G015082P05U q11EdgeS000G015082Y q11EdgeS000G015082P05LogArgument q11EdgeS000G015082P05AtanArgument q11EdgeS000G015082P05LogValue q11EdgeS000G015082P05AtanValue q11EdgeS000G015082P05
    q11EdgeS000G015082P05LogArgument_exact q11EdgeS000G015082P05AtanArgument_exact q11EdgeS000G015082P05LogValue_exact q11EdgeS000G015082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P05U = N3.frac (3828137729677184944477) (2500353365511914802500) := rfl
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
  have hInt18 : (0 : Int) * 2500353365511914802500 ≤ (3828137729677184944477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828137729677184944477 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082P05LogValue.lo = N3.frac (937013534027) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G015082P05LogValue.hi = N3.frac (937013534029) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (937013534027 : Int) * (2199023255552 : Int) = (937013534027 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.lo) = N3.frac (937013534027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (937013534029 : Int) * (2199023255552 : Int) = (937013534029 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.hi) = N3.frac (937013534029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082P05AtanValue.lo = N3.frac (1707561647565) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G015082P05AtanValue.hi = N3.frac (1707561647567) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((937013534027 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262009721525 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262009721525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219933407914336427521552364339200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3828137729677184944477 : Int) * (-1262009721525 : Int) * (219933407914336427521552364339200 : Int) = (-193245881207569995997013654270697 : Int) * 2500353365511914802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.lo) - (1 : Rat))) = N3.frac (-193245881207569995997013654270697) (219933407914336427521552364339200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (1707561647565 : Int) * (8591148746653766700060639232 : Int) = (363198445013689550213671875 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082P05AtanValue.lo) = N3.frac (363198445013689550213671875) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219933407914336427521552364339200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219933407914336427521552364339200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-193245881207569995997013654270697 : Int) * 8591148746653766700060639232 + (363198445013689550213671875 : Int) * 219933407914336427521552364339200) * (219933407914336427521552364339200 : Int) = (-183948001015219543511543654270697 : Int) * 219933407914336427521552364339200 * 8591148746653766700060639232 := rfl
  have hBridge57 : ((q11EdgeS000G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P05AtanValue.lo)) = N3.frac (-183948001015219543511543654270697) (219933407914336427521552364339200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((937013534029 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262009721523 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1262009721523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500353365511914802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3828137729677184944477 : Int) * (-1262009721523 : Int) * (5498335197858410688038809108480000 : Int) = (-4831147030181593624465986986878471 : Int) * 2500353365511914802500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4831147030181593624465986986878471) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (296246508505302300002091008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (1707561647567 : Int) * (296246508505302300002091008 : Int) = (12524084310831550010703125 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082P05AtanValue.hi) = N3.frac (12524084310831550010703125) (296246508505302300002091008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (296246508505302300002091008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4831147030181593624465986986878471 : Int) * 296246508505302300002091008 + (12524084310831550010703125 : Int) * 5498335197858410688038809108480000) * (5498335197858410688038809108480000 : Int) = (-4598700025372560056267336986878471 : Int) * 5498335197858410688038809108480000 * 296246508505302300002091008 := rfl
  have hBridge77 : ((q11EdgeS000G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P05AtanValue.hi)) = N3.frac (-4598700025372560056267336986878471) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219933407914336427521552364339200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-919610021690 : Int) * 219933407914336427521552364339200 ≤ (-183948001015219543511543654270697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73198938666860358785061909168128 rfl
  have hInt80 : (-183948001015219543511543654270697 : Int) * 1099511627776 < ((-919610021690 : Int)+1) * 219933407914336427521552364339200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146734469247476068736490455171071 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P05AtanValue.lo))) = N3.frac (-919610021690) 1099511627776 := root129_rdn_cert (-919610021690 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498335197858410688038809108480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-919610021688 : Int)-1) * 5498335197858410688038809108480000 < (-4598700025372560056267336986878471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5049150867620816059544751522709503 rfl
  have hInt84 : (-4598700025372560056267336986878471 : Int) * 1099511627776 ≤ (-919610021688 : Int) * 5498335197858410688038809108480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 449184330237594628494057585770496 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P05AtanValue.hi))) = N3.frac (-919610021688) 1099511627776 := root129_rup_cert (-919610021688 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082P05.g.lo = N3.frac (-459805010845) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-919610021690 : Int) * 549755813888 = (-459805010845 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P05AtanValue.lo))) = q11EdgeS000G015082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082P05.g.hi = N3.frac (-114951252711) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-919610021688 : Int) * 137438953472 = (-114951252711 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P05AtanValue.hi))) = q11EdgeS000G015082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082P05.l.lo = N3.frac (937013534027) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937013534027 : Int) * 2199023255552 = (937013534027 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.lo) = q11EdgeS000G015082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082P05.l.hi = N3.frac (937013534029) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (937013534029 : Int) * 2199023255552 = (937013534029 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P05LogValue.hi) = q11EdgeS000G015082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082P05.a.lo = N3.frac (1707561647565) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1707561647565 : Int) * 1099511627776 = (1707561647565 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G015082P05AtanValue.lo = q11EdgeS000G015082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082P05.a.hi = N3.frac (1707561647567) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1707561647567 : Int) * 1099511627776 = (1707561647567 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G015082P05AtanValue.hi = q11EdgeS000G015082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082P05_exact : edge (q11EdgeS000G015082X - pinnedEdge 5) q11EdgeS000G015082Y = q11EdgeS000G015082P05 := by
  rw [q11EdgeS000G015082P05U_exact]
  exact q11EdgeS000G015082P05AtU_exact

end Li2Lean.P0.Q11Data
end
