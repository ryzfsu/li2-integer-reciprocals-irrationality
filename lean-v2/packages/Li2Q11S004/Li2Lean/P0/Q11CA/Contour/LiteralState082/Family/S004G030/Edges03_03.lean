/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G030.Coordinates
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
def q11EdgeS004G030082P03U : Rat := ((1973652245979615962631 : Rat) / 1576493490738369501250)
def q11EdgeS004G030082P03LogArgument : Rat := ((6035508831536736890610072197431460788442161 : Rat) / 2485331726340449524415533245376173751562500)
def q11EdgeS004G030082P03AtanArgument : Rat := ((1973652245979615962631 : Rat) / 1462944169637500000000)
theorem q11EdgeS004G030082P03U_exact : q11EdgeS004G030082X - pinnedEdge 3 = q11EdgeS004G030082P03U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1576493490738369501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 32 - (20 : Int) * 6305973962953478005000) * (1576493490738369501250 : Int) = (1973652245979615962631 : Int) * 6305973962953478005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G030082X - pinnedEdge 3) = N3.frac (1973652245979615962631) (1576493490738369501250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082P03U = N3.frac (1973652245979615962631) (1576493490738369501250) := rfl
  have hInt9 : (1576493490738369501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1576493490738369501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1973652245979615962631 : Int) * 1576493490738369501250 = (1973652245979615962631 : Int) * 1576493490738369501250 := rfl
  have hBridge12 : (q11EdgeS004G030082X - pinnedEdge 3) = q11EdgeS004G030082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082P03LogArgument_exact : q11EdgeS004G030082P03U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082P03LogArgument := by
  have hBridge1 : q11EdgeS004G030082P03U = N3.frac (1973652245979615962631) (1576493490738369501250) := rfl
  have hInt2 : (1576493490738369501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1576493490738369501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2485331726340449524415533245376173751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973652245979615962631 : Int) * (1973652245979615962631 : Int) * (2485331726340449524415533245376173751562500 : Int) = (3895303188060382513728665947431460788442161 : Int) * 1576493490738369501250 * 1576493490738369501250 := rfl
  have hBridge6 : (q11EdgeS004G030082P03U * q11EdgeS004G030082P03U) = N3.frac (3895303188060382513728665947431460788442161) (2485331726340449524415533245376173751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03U ^ 2) = (q11EdgeS004G030082P03U * q11EdgeS004G030082P03U) := pow_two q11EdgeS004G030082P03U
  have hBridge8 : (q11EdgeS004G030082P03U ^ 2) = N3.frac (3895303188060382513728665947431460788442161) (2485331726340449524415533245376173751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt10 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170355335710000000 : Int) * (1170355335710000000 : Int) * (1590612304857887695625941277040751201 : Int) = (1369731611824866801204100000000000000 : Int) * 1261194792590695601 * 1261194792590695601 := rfl
  have hBridge14 : (q11EdgeS004G030082Y * q11EdgeS004G030082Y) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G030082Y ^ 2) = (q11EdgeS004G030082Y * q11EdgeS004G030082Y) := pow_two q11EdgeS004G030082Y
  have hBridge16 : (q11EdgeS004G030082Y ^ 2) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := hBridge15.trans hBridge14
  have hInt17 : (2485331726340449524415533245376173751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2485331726340449524415533245376173751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3895303188060382513728665947431460788442161 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 2485331726340449524415533245376173751562500) * (2485331726340449524415533245376173751562500 : Int) = (6035508831536736890610072197431460788442161 : Int) * 2485331726340449524415533245376173751562500 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082P03U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (6035508831536736890610072197431460788442161) (2485331726340449524415533245376173751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082P03LogArgument = N3.frac (6035508831536736890610072197431460788442161) (2485331726340449524415533245376173751562500) := rfl
  have hInt23 : (2485331726340449524415533245376173751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2485331726340449524415533245376173751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6035508831536736890610072197431460788442161 : Int) * 2485331726340449524415533245376173751562500 = (6035508831536736890610072197431460788442161 : Int) * 2485331726340449524415533245376173751562500 := rfl
  have hBridge26 : ((q11EdgeS004G030082P03U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082P03AtanArgument_exact : q11EdgeS004G030082P03U / q11EdgeS004G030082Y = q11EdgeS004G030082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G030082P03U = N3.frac (1973652245979615962631) (1576493490738369501250) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (1576493490738369501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1462944169637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1973652245979615962631 : Int) * 1261194792590695601 * (1462944169637500000000 : Int) = (1973652245979615962631 : Int) * 1576493490738369501250 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082P03U / q11EdgeS004G030082Y) = N3.frac (1973652245979615962631) (1462944169637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082P03AtanArgument = N3.frac (1973652245979615962631) (1462944169637500000000) := rfl
  have hInt10 : (1462944169637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1462944169637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1973652245979615962631 : Int) * 1462944169637500000000 = (1973652245979615962631 : Int) * 1462944169637500000000 := rfl
  have hBridge13 : (q11EdgeS004G030082P03U / q11EdgeS004G030082Y) = q11EdgeS004G030082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082P03LogK : Int := 1
def q11EdgeS004G030082P03LogDown : Rat := ((1335055612393 : Rat) / 1099511627776)
def q11EdgeS004G030082P03LogUp : Rat := ((667527806197 : Rat) / 549755813888)
def q11EdgeS004G030082P03LogY : Rat := ((235543984617 : Rat) / 2434567240169)
theorem q11EdgeS004G030082P03LogK_exact : logRed q11EdgeS004G030082P03LogArgument = q11EdgeS004G030082P03LogK := by
  have hBridge1 : q11EdgeS004G030082P03LogArgument = N3.frac (6035508831536736890610072197431460788442161) (2485331726340449524415533245376173751562500) := rfl
  have hInt2 : (2485331726340449524415533245376173751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-559814385618870678566679828581862229662559 : Int) * 6035508831536736890610072197431460788442161 + (1359482371151757987369007509780748717389644 : Int) * 2485331726340449524415533245376173751562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082P03LogArgument.num = (6035508831536736890610072197431460788442161 : Int) ∧ q11EdgeS004G030082P03LogArgument.den = (2485331726340449524415533245376173751562500 : Nat) := N3.canonical hInt2 (-559814385618870678566679828581862229662559) (1359482371151757987369007509780748717389644) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6035508831536736890610072197431460788442161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6035508831536736890610072197431460788442161 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6035508831536736890610072197431460788442161 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2485331726340449524415533245376173751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2485331726340449524415533245376173751562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2485331726340449524415533245376173751562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2485331726340449524415533245376173751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6035508831536736890610072197431460788442161 : Int) * 1 * (9941326905361798097662132981504695006250000 : Int) = (6035508831536736890610072197431460788442161 : Int) * 2485331726340449524415533245376173751562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082P03LogArgument / pow2z (2 : Int)) = N3.frac (6035508831536736890610072197431460788442161) (9941326905361798097662132981504695006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (9941326905361798097662132981504695006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9941326905361798097662132981504695006249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6035508831536736890610072197431460788442161 : Int) * 3 ≤ (4 : Int) * 9941326905361798097662132981504695006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21658781126836981718818315333724397659673517 rfl
  have hBridge42 : (q11EdgeS004G030082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (9941326905361798097662132981504695006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9941326905361798097662132981504695006249999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (6035508831536736890610072197431460788442161 : Int) * 3 < (2 : Int) * 9941326905361798097662132981504695006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1776127316113385523494049370715007647173516 rfl
  have hBridge46 : (q11EdgeS004G030082P03LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G030082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6035508831536736890610072197431460788442161 : Int) - (Nat.log2 2485331726340449524415533245376173751562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G030082P03LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G030082P03LogDown_exact : rdn (q11EdgeS004G030082P03LogArgument / pow2z q11EdgeS004G030082P03LogK) = q11EdgeS004G030082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G030082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P03LogArgument = N3.frac (6035508831536736890610072197431460788442161) (2485331726340449524415533245376173751562500) := rfl
  have hInt10 : (2485331726340449524415533245376173751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4970663452680899048831066490752347503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6035508831536736890610072197431460788442161 : Int) * 1 * (4970663452680899048831066490752347503125000 : Int) = (6035508831536736890610072197431460788442161 : Int) * 2485331726340449524415533245376173751562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P03LogArgument / pow2z q11EdgeS004G030082P03LogK) = N3.frac (6035508831536736890610072197431460788442161) (4970663452680899048831066490752347503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4970663452680899048831066490752347503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1335055612393 : Int) * 4970663452680899048831066490752347503125000 ≤ (6035508831536736890610072197431460788442161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 979884887138646884069930606665452108938936 rfl
  have hInt18 : (6035508831536736890610072197431460788442161 : Int) * 1099511627776 < ((1335055612393 : Int)+1) * 4970663452680899048831066490752347503125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3990778565542252164761135884086895394186063 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082P03LogArgument / pow2z q11EdgeS004G030082P03LogK)) = N3.frac (1335055612393) 1099511627776 := root129_rdn_cert (1335055612393 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P03LogDown = N3.frac (1335055612393) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1335055612393 : Int) * 1099511627776 = (1335055612393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082P03LogArgument / pow2z q11EdgeS004G030082P03LogK)) = q11EdgeS004G030082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P03LogUp_exact : rup (q11EdgeS004G030082P03LogArgument / pow2z q11EdgeS004G030082P03LogK) = q11EdgeS004G030082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G030082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P03LogArgument = N3.frac (6035508831536736890610072197431460788442161) (2485331726340449524415533245376173751562500) := rfl
  have hInt10 : (2485331726340449524415533245376173751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4970663452680899048831066490752347503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6035508831536736890610072197431460788442161 : Int) * 1 * (4970663452680899048831066490752347503125000 : Int) = (6035508831536736890610072197431460788442161 : Int) * 2485331726340449524415533245376173751562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P03LogArgument / pow2z q11EdgeS004G030082P03LogK) = N3.frac (6035508831536736890610072197431460788442161) (4970663452680899048831066490752347503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4970663452680899048831066490752347503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1335055612394 : Int)-1) * 4970663452680899048831066490752347503125000 < (6035508831536736890610072197431460788442161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 979884887138646884069930606665452108938935 rfl
  have hInt18 : (6035508831536736890610072197431460788442161 : Int) * 1099511627776 ≤ (1335055612394 : Int) * 4970663452680899048831066490752347503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3990778565542252164761135884086895394186064 rfl
  have hBridge19 : (rup (q11EdgeS004G030082P03LogArgument / pow2z q11EdgeS004G030082P03LogK)) = N3.frac (1335055612394) 1099511627776 := root129_rup_cert (1335055612394 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P03LogUp = N3.frac (667527806197) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1335055612394 : Int) * 549755813888 = (667527806197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082P03LogArgument / pow2z q11EdgeS004G030082P03LogK)) = q11EdgeS004G030082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P03LogY_exact : logCoordinate q11EdgeS004G030082P03LogDown = q11EdgeS004G030082P03LogY := by
  have hBridge1 : q11EdgeS004G030082P03LogDown = N3.frac (1335055612393) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1335055612393 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (235543984617 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082P03LogDown - (1 : Rat)) = N3.frac (235543984617) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1335055612393 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2434567240169 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082P03LogDown + (1 : Rat)) = N3.frac (2434567240169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235543984617 : Int) * 1099511627776 * (2434567240169 : Int) = (235543984617 : Int) * 1099511627776 * (2434567240169 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082P03LogDown - (1 : Rat)) / (q11EdgeS004G030082P03LogDown + (1 : Rat))) = N3.frac (235543984617) (2434567240169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082P03LogDown = ((q11EdgeS004G030082P03LogDown - (1 : Rat)) / (q11EdgeS004G030082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082P03LogDown = N3.frac (235543984617) (2434567240169) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt23 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235543984617 : Int) * 2434567240169 = (235543984617 : Int) * 2434567240169 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082P03LogDown = q11EdgeS004G030082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082P03LogH0 : Rat := ((2825134127466394412163617335515756615867411223703432922428747815819526231914970299845244202849641342414354338816499519037375692 : Rat) / 2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385)
def q11EdgeS004G030082P03LogH1 : Rat := ((477841173213772223151664263871264492659795787454566331693401182884563803438886872036291739505308939489 : Rat) / 1425463740481474172913790078395273871462637336558417150607416708700335127687007008255307791107979116355)
def q11EdgeS004G030082P03LogH2 : Rat := ((16141228946021243200447511947490110271337008635636924932159674247676141999712 : Rat) / 80166213742809351136323676662666094227404348365657540404025957475608587755185)
def q11EdgeS004G030082P03LogH3 : Rat := ((389272934523544170252256072355129818900570373134615 : Rat) / 2705065717218634860601734973208428301909728256545517)
def q11EdgeS004G030082P03LogH4 : Rat := ((65697622834148396392364372 : Rat) / 586784647043506031387707539)
def q11EdgeS004G030082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P03LogP1 : Rat := ((55480968689253532636689 : Rat) / 5927117646904101327148561)
def q11EdgeS004G030082P03LogP2 : Rat := ((3078137886697930851276628322059308476468882721 : Rat) / 35130723600242011176645908742966601323502964370721)
def q11EdgeS004G030082P03LogP3 : Rat := ((170778071713092939575272564362067863484175925866889286117517042750769 : Rat) / 208223931799504808146295264058872972019232073677032572477989499936645682481)
def q11EdgeS004G030082P03LogP4 : Rat := ((9474932849525203786732749682106453002287248510673965689628895662031108339430337398052363841 : Rat) / 1234167740676601015509774959649587767500118906111183680179581565974316127867538535285980771522059841)
def q11EdgeS004G030082P03LogP5 : Rat := ((525678452757287584515855263721633223848240355597915518976435211136515382063019354400485717669721873986897893562449 : Rat) / 7315057395004046550599162898522601279331411508890141412740113088184569155079356079223783935552916094229252987419597739038801)
def q11EdgeS004G030082P03LogP6 : Rat := ((29165149778042314837270756154057919218803596374845804514546541760540481450342670187436385981707127012868576652551484058754068774250091361 : Rat) / 43357205774044829650452784187087489353794396631933086029516696470662533191553982882008966147086500153443842635894915201298145160517668548298270315361)
theorem q11EdgeS004G030082P03LogH6_exact : hsum (q11EdgeS004G030082P03LogY ^ 2) 6 0 = q11EdgeS004G030082P03LogH6 := by
  have hBridge1 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt2 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge6 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge8 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082P03LogH5_exact : hsum (q11EdgeS004G030082P03LogY ^ 2) 5 1 = q11EdgeS004G030082P03LogH5 := by
  have hBridge1 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt2 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge6 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge8 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55480968689253532636689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5927117646904101327148561 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH6)) = q11EdgeS004G030082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P03LogY ^ 2) 5 0 q11EdgeS004G030082P03LogH6 q11EdgeS004G030082P03LogH5 q11EdgeS004G030082P03LogH6_exact hBridge32
theorem q11EdgeS004G030082P03LogH4_exact : hsum (q11EdgeS004G030082P03LogY ^ 2) 4 2 = q11EdgeS004G030082P03LogH4 := by
  have hBridge1 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt2 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge6 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge8 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P03LogH4 = N3.frac (65697622834148396392364372) (586784647043506031387707539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65198294115945114598634171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55480968689253532636689 : Int) * (1 : Int) * (65198294115945114598634171 : Int) = (55480968689253532636689 : Int) * 5927117646904101327148561 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH5) = N3.frac (55480968689253532636689) (65198294115945114598634171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65198294115945114598634171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (586784647043506031387707539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65198294115945114598634171 + (55480968689253532636689 : Int) * 9) * (586784647043506031387707539 : Int) = (65697622834148396392364372 : Int) * 9 * 65198294115945114598634171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH5)) = N3.frac (65697622834148396392364372) (586784647043506031387707539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (586784647043506031387707539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (586784647043506031387707539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65697622834148396392364372 : Int) * 586784647043506031387707539 = (65697622834148396392364372 : Int) * 586784647043506031387707539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH5)) = q11EdgeS004G030082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P03LogY ^ 2) 4 1 q11EdgeS004G030082P03LogH5 q11EdgeS004G030082P03LogH4 q11EdgeS004G030082P03LogH5_exact hBridge32
theorem q11EdgeS004G030082P03LogH3_exact : hsum (q11EdgeS004G030082P03LogY ^ 2) 3 3 = q11EdgeS004G030082P03LogH3 := by
  have hBridge1 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt2 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge6 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge8 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P03LogH3 = N3.frac (389272934523544170252256072355129818900570373134615) (2705065717218634860601734973208428301909728256545517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P03LogH4 = N3.frac (65697622834148396392364372) (586784647043506031387707539) := rfl
  have hInt19 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (586784647043506031387707539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (386437959602662122943104996172632614558532608077931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55480968689253532636689 : Int) * (65697622834148396392364372 : Int) * (386437959602662122943104996172632614558532608077931 : Int) = (404996417268863901307296597499600620291109293812 : Int) * 5927117646904101327148561 * 586784647043506031387707539 := rfl
  have hBridge23 : ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH4) = N3.frac (404996417268863901307296597499600620291109293812) (386437959602662122943104996172632614558532608077931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (386437959602662122943104996172632614558532608077931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2705065717218634860601734973208428301909728256545517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 386437959602662122943104996172632614558532608077931 + (404996417268863901307296597499600620291109293812 : Int) * 7) * (2705065717218634860601734973208428301909728256545517 : Int) = (389272934523544170252256072355129818900570373134615 : Int) * 7 * 386437959602662122943104996172632614558532608077931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH4)) = N3.frac (389272934523544170252256072355129818900570373134615) (2705065717218634860601734973208428301909728256545517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2705065717218634860601734973208428301909728256545517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2705065717218634860601734973208428301909728256545517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (389272934523544170252256072355129818900570373134615 : Int) * 2705065717218634860601734973208428301909728256545517 = (389272934523544170252256072355129818900570373134615 : Int) * 2705065717218634860601734973208428301909728256545517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH4)) = q11EdgeS004G030082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P03LogY ^ 2) 3 2 q11EdgeS004G030082P03LogH4 q11EdgeS004G030082P03LogH3 q11EdgeS004G030082P03LogH4_exact hBridge32
theorem q11EdgeS004G030082P03LogH2_exact : hsum (q11EdgeS004G030082P03LogY ^ 2) 2 4 = q11EdgeS004G030082P03LogH2 := by
  have hBridge1 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt2 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge6 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge8 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P03LogH2 = N3.frac (16141228946021243200447511947490110271337008635636924932159674247676141999712) (80166213742809351136323676662666094227404348365657540404025957475608587755185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P03LogH3 = N3.frac (389272934523544170252256072355129818900570373134615) (2705065717218634860601734973208428301909728256545517) := rfl
  have hInt19 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2705065717218634860601734973208428301909728256545517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16033242748561870227264735332533218845480869673131508080805191495121717551037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55480968689253532636689 : Int) * (389272934523544170252256072355129818900570373134615 : Int) * (16033242748561870227264735332533218845480869673131508080805191495121717551037 : Int) = (21597239491874594636555322991378285171227792501083370270896550510884889735 : Int) * 5927117646904101327148561 * 2705065717218634860601734973208428301909728256545517 := rfl
  have hBridge23 : ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH3) = N3.frac (21597239491874594636555322991378285171227792501083370270896550510884889735) (16033242748561870227264735332533218845480869673131508080805191495121717551037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16033242748561870227264735332533218845480869673131508080805191495121717551037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80166213742809351136323676662666094227404348365657540404025957475608587755185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16033242748561870227264735332533218845480869673131508080805191495121717551037 + (21597239491874594636555322991378285171227792501083370270896550510884889735 : Int) * 5) * (80166213742809351136323676662666094227404348365657540404025957475608587755185 : Int) = (16141228946021243200447511947490110271337008635636924932159674247676141999712 : Int) * 5 * 16033242748561870227264735332533218845480869673131508080805191495121717551037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH3)) = N3.frac (16141228946021243200447511947490110271337008635636924932159674247676141999712) (80166213742809351136323676662666094227404348365657540404025957475608587755185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80166213742809351136323676662666094227404348365657540404025957475608587755185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80166213742809351136323676662666094227404348365657540404025957475608587755185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16141228946021243200447511947490110271337008635636924932159674247676141999712 : Int) * 80166213742809351136323676662666094227404348365657540404025957475608587755185 = (16141228946021243200447511947490110271337008635636924932159674247676141999712 : Int) * 80166213742809351136323676662666094227404348365657540404025957475608587755185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH3)) = q11EdgeS004G030082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P03LogY ^ 2) 2 3 q11EdgeS004G030082P03LogH3 q11EdgeS004G030082P03LogH2 q11EdgeS004G030082P03LogH3_exact hBridge32
theorem q11EdgeS004G030082P03LogH1_exact : hsum (q11EdgeS004G030082P03LogY ^ 2) 1 5 = q11EdgeS004G030082P03LogH1 := by
  have hBridge1 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt2 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge6 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge8 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P03LogH1 = N3.frac (477841173213772223151664263871264492659795787454566331693401182884563803438886872036291739505308939489) (1425463740481474172913790078395273871462637336558417150607416708700335127687007008255307791107979116355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P03LogH2 = N3.frac (16141228946021243200447511947490110271337008635636924932159674247676141999712) (80166213742809351136323676662666094227404348365657540404025957475608587755185) := rfl
  have hInt19 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80166213742809351136323676662666094227404348365657540404025957475608587755185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (475154580160491390971263359465091290487545778852805716869138902900111709229002336085102597035993038785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55480968689253532636689 : Int) * (16141228946021243200447511947490110271337008635636924932159674247676141999712 : Int) * (475154580160491390971263359465091290487545778852805716869138902900111709229002336085102597035993038785 : Int) = (895531017760277393466968135391067390750002867253538274754093328150698069961511983729714156438633568 : Int) * 5927117646904101327148561 * 80166213742809351136323676662666094227404348365657540404025957475608587755185 := rfl
  have hBridge23 : ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH2) = N3.frac (895531017760277393466968135391067390750002867253538274754093328150698069961511983729714156438633568) (475154580160491390971263359465091290487545778852805716869138902900111709229002336085102597035993038785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (475154580160491390971263359465091290487545778852805716869138902900111709229002336085102597035993038785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1425463740481474172913790078395273871462637336558417150607416708700335127687007008255307791107979116355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 475154580160491390971263359465091290487545778852805716869138902900111709229002336085102597035993038785 + (895531017760277393466968135391067390750002867253538274754093328150698069961511983729714156438633568 : Int) * 3) * (1425463740481474172913790078395273871462637336558417150607416708700335127687007008255307791107979116355 : Int) = (477841173213772223151664263871264492659795787454566331693401182884563803438886872036291739505308939489 : Int) * 3 * 475154580160491390971263359465091290487545778852805716869138902900111709229002336085102597035993038785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH2)) = N3.frac (477841173213772223151664263871264492659795787454566331693401182884563803438886872036291739505308939489) (1425463740481474172913790078395273871462637336558417150607416708700335127687007008255307791107979116355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1425463740481474172913790078395273871462637336558417150607416708700335127687007008255307791107979116355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1425463740481474172913790078395273871462637336558417150607416708700335127687007008255307791107979116355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (477841173213772223151664263871264492659795787454566331693401182884563803438886872036291739505308939489 : Int) * 1425463740481474172913790078395273871462637336558417150607416708700335127687007008255307791107979116355 = (477841173213772223151664263871264492659795787454566331693401182884563803438886872036291739505308939489 : Int) * 1425463740481474172913790078395273871462637336558417150607416708700335127687007008255307791107979116355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH2)) = q11EdgeS004G030082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P03LogY ^ 2) 1 4 q11EdgeS004G030082P03LogH2 q11EdgeS004G030082P03LogH1 q11EdgeS004G030082P03LogH2_exact hBridge32
theorem q11EdgeS004G030082P03LogH0_exact : hsum (q11EdgeS004G030082P03LogY ^ 2) 0 6 = q11EdgeS004G030082P03LogH0 := by
  have hBridge1 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt2 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge6 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge8 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P03LogH0 = N3.frac (2825134127466394412163617335515756615867411223703432922428747815819526231914970299845244202849641342414354338816499519037375692) (2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P03LogH1 = N3.frac (477841173213772223151664263871264492659795787454566331693401182884563803438886872036291739505308939489) (1425463740481474172913790078395273871462637336558417150607416708700335127687007008255307791107979116355) := rfl
  have hInt19 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1425463740481474172913790078395273871462637336558417150607416708700335127687007008255307791107979116355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55480968689253532636689 : Int) * (477841173213772223151664263871264492659795787454566331693401182884563803438886872036291739505308939489 : Int) * (2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 : Int) = (8837030389836490182939619584555123324817792780728478523804276868467107209418209344087387661768646136091938659954389507437307 : Int) * 5927117646904101327148561 * 1425463740481474172913790078395273871462637336558417150607416708700335127687007008255307791107979116355 := rfl
  have hBridge23 : ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH1) = N3.frac (8837030389836490182939619584555123324817792780728478523804276868467107209418209344087387661768646136091938659954389507437307) (2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 + (8837030389836490182939619584555123324817792780728478523804276868467107209418209344087387661768646136091938659954389507437307 : Int) * 1) * (2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 : Int) = (2825134127466394412163617335515756615867411223703432922428747815819526231914970299845244202849641342414354338816499519037375692 : Int) * 1 * 2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH1)) = N3.frac (2825134127466394412163617335515756615867411223703432922428747815819526231914970299845244202849641342414354338816499519037375692) (2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2825134127466394412163617335515756615867411223703432922428747815819526231914970299845244202849641342414354338816499519037375692 : Int) * 2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 = (2825134127466394412163617335515756615867411223703432922428747815819526231914970299845244202849641342414354338816499519037375692 : Int) * 2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P03LogY ^ 2) * q11EdgeS004G030082P03LogH1)) = q11EdgeS004G030082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P03LogY ^ 2) 0 5 q11EdgeS004G030082P03LogH1 q11EdgeS004G030082P03LogH0 q11EdgeS004G030082P03LogH1_exact hBridge32
theorem q11EdgeS004G030082P03LogP0_exact : (q11EdgeS004G030082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P03LogP0 := by
  have hBridge1 : q11EdgeS004G030082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082P03LogP1_exact : (q11EdgeS004G030082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P03LogP1 := by
  have hBridge1 : q11EdgeS004G030082P03LogP1 = N3.frac (55480968689253532636689) (5927117646904101327148561) := rfl
  have hBridge2 : q11EdgeS004G030082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt4 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge8 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge10 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55480968689253532636689 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 1 * 5927117646904101327148561 := rfl
  have hBridge15 : (q11EdgeS004G030082P03LogP0 * (q11EdgeS004G030082P03LogY ^ 2)) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55480968689253532636689 : Int) * 5927117646904101327148561 = (55480968689253532636689 : Int) * 5927117646904101327148561 := rfl
  have hBridge19 : (q11EdgeS004G030082P03LogP0 * (q11EdgeS004G030082P03LogY ^ 2)) = q11EdgeS004G030082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P03LogY ^ 2) 0 q11EdgeS004G030082P03LogP0 q11EdgeS004G030082P03LogP1 q11EdgeS004G030082P03LogP0_exact hBridge19
theorem q11EdgeS004G030082P03LogP2_exact : (q11EdgeS004G030082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P03LogP2 := by
  have hBridge1 : q11EdgeS004G030082P03LogP2 = N3.frac (3078137886697930851276628322059308476468882721) (35130723600242011176645908742966601323502964370721) := rfl
  have hBridge2 : q11EdgeS004G030082P03LogP1 = N3.frac (55480968689253532636689) (5927117646904101327148561) := rfl
  have hBridge3 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt4 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge8 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge10 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge9.trans hBridge8
  have hInt11 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35130723600242011176645908742966601323502964370721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55480968689253532636689 : Int) * (55480968689253532636689 : Int) * (35130723600242011176645908742966601323502964370721 : Int) = (3078137886697930851276628322059308476468882721 : Int) * 5927117646904101327148561 * 5927117646904101327148561 := rfl
  have hBridge15 : (q11EdgeS004G030082P03LogP1 * (q11EdgeS004G030082P03LogY ^ 2)) = N3.frac (3078137886697930851276628322059308476468882721) (35130723600242011176645908742966601323502964370721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35130723600242011176645908742966601323502964370721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35130723600242011176645908742966601323502964370721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3078137886697930851276628322059308476468882721 : Int) * 35130723600242011176645908742966601323502964370721 = (3078137886697930851276628322059308476468882721 : Int) * 35130723600242011176645908742966601323502964370721 := rfl
  have hBridge19 : (q11EdgeS004G030082P03LogP1 * (q11EdgeS004G030082P03LogY ^ 2)) = q11EdgeS004G030082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P03LogY ^ 2) 1 q11EdgeS004G030082P03LogP1 q11EdgeS004G030082P03LogP2 q11EdgeS004G030082P03LogP1_exact hBridge19
theorem q11EdgeS004G030082P03LogP3_exact : (q11EdgeS004G030082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P03LogP3 := by
  have hBridge1 : q11EdgeS004G030082P03LogP3 = N3.frac (170778071713092939575272564362067863484175925866889286117517042750769) (208223931799504808146295264058872972019232073677032572477989499936645682481) := rfl
  have hBridge2 : q11EdgeS004G030082P03LogP2 = N3.frac (3078137886697930851276628322059308476468882721) (35130723600242011176645908742966601323502964370721) := rfl
  have hBridge3 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt4 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge8 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge10 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge9.trans hBridge8
  have hInt11 : (35130723600242011176645908742966601323502964370721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (208223931799504808146295264058872972019232073677032572477989499936645682481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3078137886697930851276628322059308476468882721 : Int) * (55480968689253532636689 : Int) * (208223931799504808146295264058872972019232073677032572477989499936645682481 : Int) = (170778071713092939575272564362067863484175925866889286117517042750769 : Int) * 35130723600242011176645908742966601323502964370721 * 5927117646904101327148561 := rfl
  have hBridge15 : (q11EdgeS004G030082P03LogP2 * (q11EdgeS004G030082P03LogY ^ 2)) = N3.frac (170778071713092939575272564362067863484175925866889286117517042750769) (208223931799504808146295264058872972019232073677032572477989499936645682481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (208223931799504808146295264058872972019232073677032572477989499936645682481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (208223931799504808146295264058872972019232073677032572477989499936645682481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170778071713092939575272564362067863484175925866889286117517042750769 : Int) * 208223931799504808146295264058872972019232073677032572477989499936645682481 = (170778071713092939575272564362067863484175925866889286117517042750769 : Int) * 208223931799504808146295264058872972019232073677032572477989499936645682481 := rfl
  have hBridge19 : (q11EdgeS004G030082P03LogP2 * (q11EdgeS004G030082P03LogY ^ 2)) = q11EdgeS004G030082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P03LogY ^ 2) 2 q11EdgeS004G030082P03LogP2 q11EdgeS004G030082P03LogP3 q11EdgeS004G030082P03LogP2_exact hBridge19
theorem q11EdgeS004G030082P03LogP4_exact : (q11EdgeS004G030082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P03LogP4 := by
  have hBridge1 : q11EdgeS004G030082P03LogP4 = N3.frac (9474932849525203786732749682106453002287248510673965689628895662031108339430337398052363841) (1234167740676601015509774959649587767500118906111183680179581565974316127867538535285980771522059841) := rfl
  have hBridge2 : q11EdgeS004G030082P03LogP3 = N3.frac (170778071713092939575272564362067863484175925866889286117517042750769) (208223931799504808146295264058872972019232073677032572477989499936645682481) := rfl
  have hBridge3 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt4 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge8 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge10 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge9.trans hBridge8
  have hInt11 : (208223931799504808146295264058872972019232073677032572477989499936645682481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1234167740676601015509774959649587767500118906111183680179581565974316127867538535285980771522059841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170778071713092939575272564362067863484175925866889286117517042750769 : Int) * (55480968689253532636689 : Int) * (1234167740676601015509774959649587767500118906111183680179581565974316127867538535285980771522059841 : Int) = (9474932849525203786732749682106453002287248510673965689628895662031108339430337398052363841 : Int) * 208223931799504808146295264058872972019232073677032572477989499936645682481 * 5927117646904101327148561 := rfl
  have hBridge15 : (q11EdgeS004G030082P03LogP3 * (q11EdgeS004G030082P03LogY ^ 2)) = N3.frac (9474932849525203786732749682106453002287248510673965689628895662031108339430337398052363841) (1234167740676601015509774959649587767500118906111183680179581565974316127867538535285980771522059841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1234167740676601015509774959649587767500118906111183680179581565974316127867538535285980771522059841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1234167740676601015509774959649587767500118906111183680179581565974316127867538535285980771522059841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9474932849525203786732749682106453002287248510673965689628895662031108339430337398052363841 : Int) * 1234167740676601015509774959649587767500118906111183680179581565974316127867538535285980771522059841 = (9474932849525203786732749682106453002287248510673965689628895662031108339430337398052363841 : Int) * 1234167740676601015509774959649587767500118906111183680179581565974316127867538535285980771522059841 := rfl
  have hBridge19 : (q11EdgeS004G030082P03LogP3 * (q11EdgeS004G030082P03LogY ^ 2)) = q11EdgeS004G030082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P03LogY ^ 2) 3 q11EdgeS004G030082P03LogP3 q11EdgeS004G030082P03LogP4 q11EdgeS004G030082P03LogP3_exact hBridge19
theorem q11EdgeS004G030082P03LogP5_exact : (q11EdgeS004G030082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P03LogP5 := by
  have hBridge1 : q11EdgeS004G030082P03LogP5 = N3.frac (525678452757287584515855263721633223848240355597915518976435211136515382063019354400485717669721873986897893562449) (7315057395004046550599162898522601279331411508890141412740113088184569155079356079223783935552916094229252987419597739038801) := rfl
  have hBridge2 : q11EdgeS004G030082P03LogP4 = N3.frac (9474932849525203786732749682106453002287248510673965689628895662031108339430337398052363841) (1234167740676601015509774959649587767500118906111183680179581565974316127867538535285980771522059841) := rfl
  have hBridge3 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt4 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge8 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge10 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge9.trans hBridge8
  have hInt11 : (1234167740676601015509774959649587767500118906111183680179581565974316127867538535285980771522059841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7315057395004046550599162898522601279331411508890141412740113088184569155079356079223783935552916094229252987419597739038801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9474932849525203786732749682106453002287248510673965689628895662031108339430337398052363841 : Int) * (55480968689253532636689 : Int) * (7315057395004046550599162898522601279331411508890141412740113088184569155079356079223783935552916094229252987419597739038801 : Int) = (525678452757287584515855263721633223848240355597915518976435211136515382063019354400485717669721873986897893562449 : Int) * 1234167740676601015509774959649587767500118906111183680179581565974316127867538535285980771522059841 * 5927117646904101327148561 := rfl
  have hBridge15 : (q11EdgeS004G030082P03LogP4 * (q11EdgeS004G030082P03LogY ^ 2)) = N3.frac (525678452757287584515855263721633223848240355597915518976435211136515382063019354400485717669721873986897893562449) (7315057395004046550599162898522601279331411508890141412740113088184569155079356079223783935552916094229252987419597739038801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7315057395004046550599162898522601279331411508890141412740113088184569155079356079223783935552916094229252987419597739038801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7315057395004046550599162898522601279331411508890141412740113088184569155079356079223783935552916094229252987419597739038801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (525678452757287584515855263721633223848240355597915518976435211136515382063019354400485717669721873986897893562449 : Int) * 7315057395004046550599162898522601279331411508890141412740113088184569155079356079223783935552916094229252987419597739038801 = (525678452757287584515855263721633223848240355597915518976435211136515382063019354400485717669721873986897893562449 : Int) * 7315057395004046550599162898522601279331411508890141412740113088184569155079356079223783935552916094229252987419597739038801 := rfl
  have hBridge19 : (q11EdgeS004G030082P03LogP4 * (q11EdgeS004G030082P03LogY ^ 2)) = q11EdgeS004G030082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P03LogY ^ 2) 4 q11EdgeS004G030082P03LogP4 q11EdgeS004G030082P03LogP5 q11EdgeS004G030082P03LogP4_exact hBridge19
theorem q11EdgeS004G030082P03LogP6_exact : (q11EdgeS004G030082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P03LogP6 := by
  have hBridge1 : q11EdgeS004G030082P03LogP6 = N3.frac (29165149778042314837270756154057919218803596374845804514546541760540481450342670187436385981707127012868576652551484058754068774250091361) (43357205774044829650452784187087489353794396631933086029516696470662533191553982882008966147086500153443842635894915201298145160517668548298270315361) := rfl
  have hBridge2 : q11EdgeS004G030082P03LogP5 = N3.frac (525678452757287584515855263721633223848240355597915518976435211136515382063019354400485717669721873986897893562449) (7315057395004046550599162898522601279331411508890141412740113088184569155079356079223783935552916094229252987419597739038801) := rfl
  have hBridge3 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hInt4 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge8 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge10 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge9.trans hBridge8
  have hInt11 : (7315057395004046550599162898522601279331411508890141412740113088184569155079356079223783935552916094229252987419597739038801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43357205774044829650452784187087489353794396631933086029516696470662533191553982882008966147086500153443842635894915201298145160517668548298270315361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (525678452757287584515855263721633223848240355597915518976435211136515382063019354400485717669721873986897893562449 : Int) * (55480968689253532636689 : Int) * (43357205774044829650452784187087489353794396631933086029516696470662533191553982882008966147086500153443842635894915201298145160517668548298270315361 : Int) = (29165149778042314837270756154057919218803596374845804514546541760540481450342670187436385981707127012868576652551484058754068774250091361 : Int) * 7315057395004046550599162898522601279331411508890141412740113088184569155079356079223783935552916094229252987419597739038801 * 5927117646904101327148561 := rfl
  have hBridge15 : (q11EdgeS004G030082P03LogP5 * (q11EdgeS004G030082P03LogY ^ 2)) = N3.frac (29165149778042314837270756154057919218803596374845804514546541760540481450342670187436385981707127012868576652551484058754068774250091361) (43357205774044829650452784187087489353794396631933086029516696470662533191553982882008966147086500153443842635894915201298145160517668548298270315361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43357205774044829650452784187087489353794396631933086029516696470662533191553982882008966147086500153443842635894915201298145160517668548298270315361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43357205774044829650452784187087489353794396631933086029516696470662533191553982882008966147086500153443842635894915201298145160517668548298270315361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29165149778042314837270756154057919218803596374845804514546541760540481450342670187436385981707127012868576652551484058754068774250091361 : Int) * 43357205774044829650452784187087489353794396631933086029516696470662533191553982882008966147086500153443842635894915201298145160517668548298270315361 = (29165149778042314837270756154057919218803596374845804514546541760540481450342670187436385981707127012868576652551484058754068774250091361 : Int) * 43357205774044829650452784187087489353794396631933086029516696470662533191553982882008966147086500153443842635894915201298145160517668548298270315361 := rfl
  have hBridge19 : (q11EdgeS004G030082P03LogP5 * (q11EdgeS004G030082P03LogY ^ 2)) = q11EdgeS004G030082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P03LogY ^ 2) 5 q11EdgeS004G030082P03LogP5 q11EdgeS004G030082P03LogP6 q11EdgeS004G030082P03LogP5_exact hBridge19
def q11EdgeS004G030082P03LogPositive : QI := ⟨((243886528577 : Rat) / 274877906944), ((487773057155 : Rat) / 549755813888)⟩
theorem q11EdgeS004G030082P03LogPositive_exact : logPos q11EdgeS004G030082P03LogArgument q11EdgeS004G030082P03LogK = q11EdgeS004G030082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082P03LogArgument q11EdgeS004G030082P03LogK q11EdgeS004G030082P03LogDown q11EdgeS004G030082P03LogUp q11EdgeS004G030082P03LogY q11EdgeS004G030082P03LogH0 q11EdgeS004G030082P03LogP6 q11EdgeS004G030082P03LogPositive
    q11EdgeS004G030082P03LogDown_exact q11EdgeS004G030082P03LogUp_exact q11EdgeS004G030082P03LogY_exact q11EdgeS004G030082P03LogH0_exact q11EdgeS004G030082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P03LogDown = N3.frac (1335055612393) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P03LogUp = N3.frac (667527806197) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G030082P03LogY = N3.frac (235543984617) (2434567240169) := rfl
  have hBridge7 : q11EdgeS004G030082P03LogH0 = N3.frac (2825134127466394412163617335515756615867411223703432922428747815819526231914970299845244202849641342414354338816499519037375692) (2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385) := rfl
  have hBridge8 : q11EdgeS004G030082P03LogP6 = N3.frac (29165149778042314837270756154057919218803596374845804514546541760540481450342670187436385981707127012868576652551484058754068774250091361) (43357205774044829650452784187087489353794396631933086029516696470662533191553982882008966147086500153443842635894915201298145160517668548298270315361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1335055612393 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1335055612392 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2434567240169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2434567240168 rfl
  have hInt15 : (0 : Int) * 2434567240169 ≤ (235543984617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235543984617 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G030082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235543984617 : Int) * (2825134127466394412163617335515756615867411223703432922428747815819526231914970299845244202849641342414354338816499519037375692 : Int) * (6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065 : Int) = (665443349460906122603121839363797904088989487387614550050648329807966836018407738758760077996624347921613908022180768697927518644497729964 : Int) * 2434567240169 * 2816297097076557921980677715931201492542593430922704443904943538951059124705552090501156815187872696278262400156545129529938385 := rfl
  have hBridge21 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogH0) = N3.frac (665443349460906122603121839363797904088989487387614550050648329807966836018407738758760077996624347921613908022180768697927518644497729964) (6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (665443349460906122603121839363797904088989487387614550050648329807966836018407738758760077996624347921613908022180768697927518644497729964 : Int) * (6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065 : Int) = (1330886698921812245206243678727595808177978974775229100101296659615933672036815477517520155993248695843227816044361537395855037288995459928 : Int) * 1 * 6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogH0)) = N3.frac (1330886698921812245206243678727595808177978974775229100101296659615933672036815477517520155993248695843227816044361537395855037288995459928) (6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (43357205774044829650452784187087489353794396631933086029516696470662533191553982882008966147086500153443842635894915201298145160517668548298270315361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (105556032802755752334186575759599753122214393436461882150359713799486946107111939525432437475025329998686970986997018037124710349580243820992812643104767056936009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235543984617 : Int) * (29165149778042314837270756154057919218803596374845804514546541760540481450342670187436385981707127012868576652551484058754068774250091361 : Int) * (105556032802755752334186575759599753122214393436461882150359713799486946107111939525432437475025329998686970986997018037124710349580243820992812643104767056936009 : Int) = (6869675590671699970405173845815376606600902961660957144321339785175295260345287756008220606341297968518381180091272114935689099548123565246228593737 : Int) * 2434567240169 * 43357205774044829650452784187087489353794396631933086029516696470662533191553982882008966147086500153443842635894915201298145160517668548298270315361 := rfl
  have hBridge31 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogP6) = N3.frac (6869675590671699970405173845815376606600902961660957144321339785175295260345287756008220606341297968518381180091272114935689099548123565246228593737) (105556032802755752334186575759599753122214393436461882150359713799486946107111939525432437475025329998686970986997018037124710349580243820992812643104767056936009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2434567240169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (235543984617 : Int) * (235543984617 : Int) * (5927117646904101327148561 : Int) = (55480968689253532636689 : Int) * 2434567240169 * 2434567240169 := rfl
  have hBridge36 : (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) = N3.frac (55480968689253532636689) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G030082P03LogY ^ 2) = (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogY) := pow_two q11EdgeS004G030082P03LogY
  have hBridge38 : (q11EdgeS004G030082P03LogY ^ 2) = N3.frac (55480968689253532636689) (5927117646904101327148561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5927117646904101327148561 - (55480968689253532636689 : Int) * 1) * (5927117646904101327148561 : Int) = (5871636678214847794511872 : Int) * 1 * 5927117646904101327148561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G030082P03LogY ^ 2)) = N3.frac (5871636678214847794511872) (5927117646904101327148561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (105556032802755752334186575759599753122214393436461882150359713799486946107111939525432437475025329998686970986997018037124710349580243820992812643104767056936009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5927117646904101327148561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (104567972281643868219065334565405850844238956761093872797061074390234008493008975057989197297025064621800368149982192864816387699460929677166822674168838008864768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5871636678214847794511872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6869675590671699970405173845815376606600902961660957144321339785175295260345287756008220606341297968518381180091272114935689099548123565246228593737 : Int) * 5927117646904101327148561 * (104567972281643868219065334565405850844238956761093872797061074390234008493008975057989197297025064621800368149982192864816387699460929677166822674168838008864768 : Int) = (6869675590671699970405173845815376606600902961660957144321339785175295260345287756008220606341297968518381180091272114935689099548123565246228593737 : Int) * 105556032802755752334186575759599753122214393436461882150359713799486946107111939525432437475025329998686970986997018037124710349580243820992812643104767056936009 * (5871636678214847794511872 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogP6) / ((1 : Rat) - (q11EdgeS004G030082P03LogY ^ 2))) = N3.frac (6869675590671699970405173845815376606600902961660957144321339785175295260345287756008220606341297968518381180091272114935689099548123565246228593737) (104567972281643868219065334565405850844238956761093872797061074390234008493008975057989197297025064621800368149982192864816387699460929677166822674168838008864768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (104567972281643868219065334565405850844238956761093872797061074390234008493008975057989197297025064621800368149982192864816387699460929677166822674168838008864768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (52283986140821934109532667282702925422119478380546936398530537195117004246504487528994598648512532310900184074991096432408193849730464838583411337084419004432384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6869675590671699970405173845815376606600902961660957144321339785175295260345287756008220606341297968518381180091272114935689099548123565246228593737 : Int) * (52283986140821934109532667282702925422119478380546936398530537195117004246504487528994598648512532310900184074991096432408193849730464838583411337084419004432384 : Int) = (6869675590671699970405173845815376606600902961660957144321339785175295260345287756008220606341297968518381180091272114935689099548123565246228593737 : Int) * 1 * 104567972281643868219065334565405850844238956761093872797061074390234008493008975057989197297025064621800368149982192864816387699460929677166822674168838008864768 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogP6) / ((1 : Rat) - (q11EdgeS004G030082P03LogY ^ 2)))) = N3.frac (6869675590671699970405173845815376606600902961660957144321339785175295260345287756008220606341297968518381180091272114935689099548123565246228593737) (52283986140821934109532667282702925422119478380546936398530537195117004246504487528994598648512532310900184074991096432408193849730464838583411337084419004432384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G030082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G030082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G030082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G030082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((667527806197 : Int) * 1099511627776 - (1335055612393 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G030082P03LogUp - q11EdgeS004G030082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1335055612393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1335055612393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1335055612393 : Int) = (1 : Int) * 1099511627776 * (1335055612393 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G030082P03LogUp - q11EdgeS004G030082P03LogDown) / q11EdgeS004G030082P03LogDown) = N3.frac (1) (1335055612393) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (52283986140821934109532667282702925422119478380546936398530537195117004246504487528994598648512532310900184074991096432408193849730464838583411337084419004432384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1330886698921812245206243678727595808177978974775229100101296659615933672036815477517520155993248695843227816044361537395855037288995459928 : Int) * 52283986140821934109532667282702925422119478380546936398530537195117004246504487528994598648512532310900184074991096432408193849730464838583411337084419004432384 - (6869675590671699970405173845815376606600902961660957144321339785175295260345287756008220606341297968518381180091272114935689099548123565246228593737 : Int) * 6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065) * (20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840 : Int) = (3907241577966152127493115012680321170587437455422163579179873058368092472048553453598923178332319423497706610822010793556267176845415168028645754363749643439543863 : Int) * 6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065 * 52283986140821934109532667282702925422119478380546936398530537195117004246504487528994598648512532310900184074991096432408193849730464838583411337084419004432384 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogP6) / ((1 : Rat) - (q11EdgeS004G030082P03LogY ^ 2))))) = N3.frac (3907241577966152127493115012680321170587437455422163579179873058368092472048553453598923178332319423497706610822010793556267176845415168028645754363749643439543863) (20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G030082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1919682947560924971787460031875670078994369428301865626662660295497898734560416002146045730560047620744378172766835415504184210981963058743916832425832873984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3907241577966152127493115012680321170587437455422163579179873058368092472048553453598923178332319423497706610822010793556267176845415168028645754363749643439543863 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840) * (1919682947560924971787460031875670078994369428301865626662660295497898734560416002146045730560047620744378172766835415504184210981963058743916832425832873984000000000000000000000 : Int) = (1703246416760955253679367254865713588266634591266727250479422463717099337475821540553182000186360870415672353546880534787623523000430500978900980906003903263774909801484989741703 : Int) * 20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogP6) / ((1 : Rat) - (q11EdgeS004G030082P03LogY ^ 2))))) + ((q11EdgeS004G030082P03LogK : Rat) * L2.lo)) = N3.frac (1703246416760955253679367254865713588266634591266727250479422463717099337475821540553182000186360870415672353546880534787623523000430500978900980906003903263774909801484989741703) (1919682947560924971787460031875670078994369428301865626662660295497898734560416002146045730560047620744378172766835415504184210981963058743916832425832873984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (52283986140821934109532667282702925422119478380546936398530537195117004246504487528994598648512532310900184074991096432408193849730464838583411337084419004432384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1330886698921812245206243678727595808177978974775229100101296659615933672036815477517520155993248695843227816044361537395855037288995459928 : Int) * 52283986140821934109532667282702925422119478380546936398530537195117004246504487528994598648512532310900184074991096432408193849730464838583411337084419004432384 + (6869675590671699970405173845815376606600902961660957144321339785175295260345287756008220606341297968518381180091272114935689099548123565246228593737 : Int) * 6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065) * (20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840 : Int) = (3907241577971441777697932221657533154448715295409246274460351995369219903683138430949389049904445753364589410257769947064937456373915648635297809508989239456721353 : Int) * 6856464651125641898222572169018863781575675323803317501159330264999847966393940757722869867653824813416278049215921989561600718230066987065 * 52283986140821934109532667282702925422119478380546936398530537195117004246504487528994598648512532310900184074991096432408193849730464838583411337084419004432384 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogP6) / ((1 : Rat) - (q11EdgeS004G030082P03LogY ^ 2))))) = N3.frac (3907241577971441777697932221657533154448715295409246274460351995369219903683138430949389049904445753364589410257769947064937456373915648635297809508989239456721353) (20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1335055612393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3907241577971441777697932221657533154448715295409246274460351995369219903683138430949389049904445753364589410257769947064937456373915648635297809508989239456721353 : Int) * 1335055612393 + (1 : Int) * 20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840) * (20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840 : Int) = (3907241577986519302916627738605948288142122427235906837847154918379157191656738359505233700199220120347161967479113289787715088828394664807948432850215955630156233 : Int) * 20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840 * 1335055612393 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogP6) / ((1 : Rat) - (q11EdgeS004G030082P03LogY ^ 2))))) + ((q11EdgeS004G030082P03LogUp - q11EdgeS004G030082P03LogDown) / q11EdgeS004G030082P03LogDown)) = N3.frac (3907241577986519302916627738605948288142122427235906837847154918379157191656738359505233700199220120347161967479113289787715088828394664807948432850215955630156233) (20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G030082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1919682947560924971787460031875670078994369428301865626662660295497898734560416002146045730560047620744378172766835415504184210981963058743916832425832873984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3907241577986519302916627738605948288142122427235906837847154918379157191656738359505233700199220120347161967479113289787715088828394664807948432850215955630156233 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840) * (1919682947560924971787460031875670078994369428301865626662660295497898734560416002146045730560047620744378172766835415504184210981963058743916832425832873984000000000000000000000 : Int) = (1703246416762897618891201405236296508549652231258257085699263262971285518555840457896934915425867107879444009310199533236104556597599525342016275659899905189573991924743342146937 : Int) * 20129334664216444632170076903840626287515999176510570513434256820120046634904227698662920479677324939696570868871572126477154632146228962854613364777501316706467840 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogP6) / ((1 : Rat) - (q11EdgeS004G030082P03LogY ^ 2))))) + ((q11EdgeS004G030082P03LogUp - q11EdgeS004G030082P03LogDown) / q11EdgeS004G030082P03LogDown)) + ((q11EdgeS004G030082P03LogK : Rat) * L2.hi)) = N3.frac (1703246416762897618891201405236296508549652231258257085699263262971285518555840457896934915425867107879444009310199533236104556597599525342016275659899905189573991924743342146937) (1919682947560924971787460031875670078994369428301865626662660295497898734560416002146045730560047620744378172766835415504184210981963058743916832425832873984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1919682947560924971787460031875670078994369428301865626662660295497898734560416002146045730560047620744378172766835415504184210981963058743916832425832873984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (975546114308 : Int) * 1919682947560924971787460031875670078994369428301865626662660295497898734560416002146045730560047620744378172766835415504184210981963058743916832425832873984000000000000000000000 ≤ (1703246416760955253679367254865713588266634591266727250479422463717099337475821540553182000186360870415672353546880534787623523000430500978900980906003903263774909801484989741703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88718132118944245949637200112745762515298004939016286802015433847561734914434946161590899869530211436189046481768493972192648444169842146609113263366807226338092930527320342528 rfl
  have hInt114 : (1703246416760955253679367254865713588266634591266727250479422463717099337475821540553182000186360870415672353546880534787623523000430500978900980906003903263774909801484989741703 : Int) * 1099511627776 < ((975546114308 : Int)+1) * 1919682947560924971787460031875670078994369428301865626662660295497898734560416002146045730560047620744378172766835415504184210981963058743916832425832873984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1830964815441980725837822831762924316479071423362849339860644861650336999645981055984454830690517409308189126285066921531991562537793216597307719162466066757661907069472679657471 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogP6) / ((1 : Rat) - (q11EdgeS004G030082P03LogY ^ 2))))) + ((q11EdgeS004G030082P03LogK : Rat) * L2.lo))) = N3.frac (975546114308) 1099511627776 := root129_rdn_cert (975546114308 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1919682947560924971787460031875670078994369428301865626662660295497898734560416002146045730560047620744378172766835415504184210981963058743916832425832873984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((975546114310 : Int)-1) * 1919682947560924971787460031875670078994369428301865626662660295497898734560416002146045730560047620744378172766835415504184210981963058743916832425832873984000000000000000000000 < (1703246416762897618891201405236296508549652231258257085699263262971285518555840457896934915425867107879444009310199533236104556597599525342016275659899905189573991924743342146937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304688320357261006667757474601447639929852551673362659686449879806356517856984923750405225606249647389414650150332803554267080356906212620918676091313488112831414997207442522111 rfl
  have hInt118 : (1703246416762897618891201405236296508549652231258257085699263262971285518555840457896934915425867107879444009310199533236104556597599525342016275659899905189573991924743342146937 : Int) * 1099511627776 ≤ (975546114310 : Int) * 1919682947560924971787460031875670078994369428301865626662660295497898734560416002146045730560047620744378172766835415504184210981963058743916832425832873984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1614994627203663965119702557274222439064516876628502966976210415691542216703431078395640504953797973354963522616502611949917130625056846122998156334519385871168585002792557477888 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogP6) / ((1 : Rat) - (q11EdgeS004G030082P03LogY ^ 2))))) + ((q11EdgeS004G030082P03LogUp - q11EdgeS004G030082P03LogDown) / q11EdgeS004G030082P03LogDown)) + ((q11EdgeS004G030082P03LogK : Rat) * L2.hi))) = N3.frac (975546114310) 1099511627776 := root129_rup_cert (975546114310 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G030082P03LogPositive.lo = N3.frac (243886528577) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G030082P03LogPositive.hi = N3.frac (487773057155) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (975546114308 : Int) * 274877906944 = (243886528577 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogP6) / ((1 : Rat) - (q11EdgeS004G030082P03LogY ^ 2))))) + ((q11EdgeS004G030082P03LogK : Rat) * L2.lo))) = q11EdgeS004G030082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (975546114310 : Int) * 549755813888 = (487773057155 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P03LogY * q11EdgeS004G030082P03LogP6) / ((1 : Rat) - (q11EdgeS004G030082P03LogY ^ 2))))) + ((q11EdgeS004G030082P03LogUp - q11EdgeS004G030082P03LogDown) / q11EdgeS004G030082P03LogDown)) + ((q11EdgeS004G030082P03LogK : Rat) * L2.hi))) = q11EdgeS004G030082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G030082P03LogValue : QI := ⟨((243886528577 : Rat) / 274877906944), ((487773057155 : Rat) / 549755813888)⟩
theorem q11EdgeS004G030082P03LogValue_exact : logI q11EdgeS004G030082P03LogArgument = q11EdgeS004G030082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082P03LogArgument q11EdgeS004G030082P03LogK q11EdgeS004G030082P03LogPositive q11EdgeS004G030082P03LogValue q11EdgeS004G030082P03LogK_exact q11EdgeS004G030082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P03LogArgument = N3.frac (6035508831536736890610072197431460788442161) (2485331726340449524415533245376173751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2485331726340449524415533245376173751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2485331726340449524415533245376173751562499 rfl
  have hInt7 : (0 : Int) * 2485331726340449524415533245376173751562500 < (6035508831536736890610072197431460788442161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6035508831536736890610072197431460788442160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P03LogPositive.lo = N3.frac (243886528577) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G030082P03LogPositive.hi = N3.frac (487773057155) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G030082P03LogValue.lo = N3.frac (243886528577) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G030082P03LogValue.hi = N3.frac (487773057155) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (243886528577 : Int) * 274877906944 = (243886528577 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G030082P03LogPositive.lo = q11EdgeS004G030082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (487773057155 : Int) * 549755813888 = (487773057155 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G030082P03LogPositive.hi = q11EdgeS004G030082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082P03AtanMagnitude : Rat := ((1973652245979615962631 : Rat) / 1462944169637500000000)
def q11EdgeS004G030082P03AtanReduced : Rat := ((1462944169637500000000 : Rat) / 1973652245979615962631)
def q11EdgeS004G030082P03AtanRatio : Rat := ((-69180059388847887893 : Rat) / 12283441492830963850524)
def q11EdgeS004G030082P03AtanDown : Rat := ((-6192424147 : Rat) / 1099511627776)
def q11EdgeS004G030082P03AtanUp : Rat := ((-3096212073 : Rat) / 549755813888)
def q11EdgeS004G030082P03AtanIndex : Nat := 3
theorem q11EdgeS004G030082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082P03AtanArgument = q11EdgeS004G030082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082P03AtanArgument = N3.frac (1973652245979615962631) (1462944169637500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1462944169637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1462944169637499999999 rfl
  have hInt5 : (0 : Int) * 1462944169637500000000 ≤ (1973652245979615962631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1973652245979615962631 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082P03AtanMagnitude = N3.frac (1973652245979615962631) (1462944169637500000000) := rfl
  have hInt8 : (1462944169637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1462944169637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1973652245979615962631 : Int) * 1462944169637500000000 = (1973652245979615962631 : Int) * 1462944169637500000000 := rfl
  have hBridge11 : q11EdgeS004G030082P03AtanArgument = q11EdgeS004G030082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082P03AtanMagnitude = q11EdgeS004G030082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G030082P03AtanMagnitude = N3.frac (1973652245979615962631) (1462944169637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1462944169637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1462944169637499999999 rfl
  have hInt5 : (1 : Int) * 1462944169637500000000 < (1973652245979615962631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510708076342115962630 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G030082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1462944169637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1973652245979615962631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1973652245979615962631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1462944169637500000000 * (1973652245979615962631 : Int) = (1462944169637500000000 : Int) * 1 * (1973652245979615962631 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G030082P03AtanMagnitude) = N3.frac (1462944169637500000000) (1973652245979615962631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G030082P03AtanReduced = N3.frac (1462944169637500000000) (1973652245979615962631) := rfl
  have hInt14 : (1973652245979615962631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1973652245979615962631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1462944169637500000000 : Int) * 1973652245979615962631 = (1462944169637500000000 : Int) * 1973652245979615962631 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G030082P03AtanMagnitude) = q11EdgeS004G030082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G030082P03AtanIndex_exact : atIdx q11EdgeS004G030082P03AtanReduced = q11EdgeS004G030082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G030082P03AtanReduced = N3.frac (1462944169637500000000) (1973652245979615962631) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1973652245979615962631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1973652245979615962630 rfl
  have hInt12 : (1 : Int) * 1973652245979615962631 ≤ (1462944169637500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9729901111120384037369 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1973652245979615962631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1973652245979615962630 rfl
  have hInt24 : (3 : Int) * 1973652245979615962631 ≤ (1462944169637500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5782596619161152112107 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1973652245979615962631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1973652245979615962630 rfl
  have hInt36 : (5 : Int) * 1973652245979615962631 ≤ (1462944169637500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1835292127201920186845 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G030082P03AtanIndex]
theorem q11EdgeS004G030082P03AtanRatio_exact : (q11EdgeS004G030082P03AtanReduced - (q11EdgeS004G030082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082P03AtanReduced * ((q11EdgeS004G030082P03AtanIndex : Rat) / 4)) = q11EdgeS004G030082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G030082P03AtanReduced = N3.frac (1462944169637500000000) (1973652245979615962631) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G030082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G030082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G030082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1973652245979615962631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7894608983918463850524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1462944169637500000000 : Int) * 4 - (3 : Int) * 1973652245979615962631) * (7894608983918463850524 : Int) = (-69180059388847887893 : Int) * 1973652245979615962631 * 4 := rfl
  have hBridge16 : (q11EdgeS004G030082P03AtanReduced - ((q11EdgeS004G030082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-69180059388847887893) (7894608983918463850524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1973652245979615962631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (657884081993205320877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1462944169637500000000 : Int) * (3 : Int) * (657884081993205320877 : Int) = (365736042409375000000 : Int) * 1973652245979615962631 * 4 := rfl
  have hBridge22 : (q11EdgeS004G030082P03AtanReduced * ((q11EdgeS004G030082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (365736042409375000000) (657884081993205320877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (657884081993205320877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (657884081993205320877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 657884081993205320877 + (365736042409375000000 : Int) * 1) * (657884081993205320877 : Int) = (1023620124402580320877 : Int) * 1 * 657884081993205320877 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082P03AtanReduced * ((q11EdgeS004G030082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1023620124402580320877) (657884081993205320877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7894608983918463850524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (657884081993205320877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12283441492830963850524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1023620124402580320877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-69180059388847887893 : Int) * 657884081993205320877 * (12283441492830963850524 : Int) = (-69180059388847887893 : Int) * 7894608983918463850524 * (1023620124402580320877 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P03AtanReduced - ((q11EdgeS004G030082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P03AtanReduced * ((q11EdgeS004G030082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-69180059388847887893) (12283441492830963850524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082P03AtanRatio = N3.frac (-69180059388847887893) (12283441492830963850524) := rfl
  have hInt35 : (12283441492830963850524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12283441492830963850524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-69180059388847887893 : Int) * 12283441492830963850524 = (-69180059388847887893 : Int) * 12283441492830963850524 := rfl
  have hBridge38 : ((q11EdgeS004G030082P03AtanReduced - ((q11EdgeS004G030082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P03AtanReduced * ((q11EdgeS004G030082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082P03AtanDown_exact : rdn q11EdgeS004G030082P03AtanRatio = q11EdgeS004G030082P03AtanDown := by
  have hBridge1 : q11EdgeS004G030082P03AtanRatio = N3.frac (-69180059388847887893) (12283441492830963850524) := rfl
  have hInt2 : 0 < (12283441492830963850524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-6192424147 : Int) * 12283441492830963850524 ≤ (-69180059388847887893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195694978776923287060 rfl
  have hInt4 : (-69180059388847887893 : Int) * 1099511627776 < ((-6192424147 : Int)+1) * 12283441492830963850524 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12087746514054040563463 rfl
  have hBridge5 : (rdn q11EdgeS004G030082P03AtanRatio) = N3.frac (-6192424147) 1099511627776 := root129_rdn_cert (-6192424147 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6192424147 : Int) * 1099511627776 = (-6192424147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082P03AtanRatio) = q11EdgeS004G030082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082P03AtanUp_exact : rup q11EdgeS004G030082P03AtanRatio = q11EdgeS004G030082P03AtanUp := by
  have hBridge1 : q11EdgeS004G030082P03AtanRatio = N3.frac (-69180059388847887893) (12283441492830963850524) := rfl
  have hInt2 : 0 < (12283441492830963850524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-6192424146 : Int)-1) * 12283441492830963850524 < (-69180059388847887893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195694978776923287059 rfl
  have hInt4 : (-69180059388847887893 : Int) * 1099511627776 ≤ (-6192424146 : Int) * 12283441492830963850524 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12087746514054040563464 rfl
  have hBridge5 : (rup q11EdgeS004G030082P03AtanRatio) = N3.frac (-6192424146) 1099511627776 := root129_rup_cert (-6192424146 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P03AtanUp = N3.frac (-3096212073) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6192424146 : Int) * 549755813888 = (-3096212073 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082P03AtanRatio) = q11EdgeS004G030082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082P03AtanH0 : Rat := ((1278200175286831852359914685856439335210065753063279430661373923446145906942563879631122351975383875734899588313752708511339 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G030082P03AtanH1 : Rat := ((352431153658243080686014286590082076106986754577602015738804121804680447693379545683046800929365709 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G030082P03AtanH2 : Rat := ((174913896476299739990097311122626546305466319730140799082625706220859625659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G030082P03AtanH3 : Rat := ((144685092652372147737162901952451959466335611622959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G030082P03AtanH4 : Rat := ((13297838900709573783669455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G030082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P03AtanP1 : Rat := ((38346116816348677609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G030082P03AtanP2 : Rat := ((1470424674893058842507796721963017956881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G030082P03AtanP3 : Rat := ((56385076353090760842222033579077685531336579898525332177529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G030082P03AtanP4 : Rat := ((2162148724534357791512242770882844307839016041219090147067985959677255575248161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G030082P03AtanP5 : Rat := ((82910007565313781926441274099520080582314538611461669898868527301267031651619095780834824359127049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G030082P03AtanP6 : Rat := ((3179276835343874894646112136600931176879100890995180391457426089175755570427312273614998776171531631320831360772545841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G030082P03AtanH6_exact : hsum (-q11EdgeS004G030082P03AtanDown ^ 2) 6 0 = q11EdgeS004G030082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge8 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (-38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082P03AtanH5_exact : hsum (-q11EdgeS004G030082P03AtanDown ^ 2) 5 1 = q11EdgeS004G030082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge8 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (-38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-38346116816348677609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH6)) = q11EdgeS004G030082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P03AtanDown ^ 2) 5 0 q11EdgeS004G030082P03AtanH6 q11EdgeS004G030082P03AtanH5 q11EdgeS004G030082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eadda97a951fb675 : q11EdgeS004G030082P03AtanH4 = N3.frac (13297838900709573783669455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanH4_exact : hsum (-q11EdgeS004G030082P03AtanDown ^ 2) 4 2 = q11EdgeS004G030082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge8 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (-38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P03AtanH4 = N3.frac (13297838900709573783669455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eadda97a951fb675
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38346116816348677609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-38346116816348677609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH5) = N3.frac (-38346116816348677609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-38346116816348677609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297838900709573783669455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH5)) = N3.frac (13297838900709573783669455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297838900709573783669455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297838900709573783669455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH5)) = q11EdgeS004G030082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P03AtanDown ^ 2) 4 1 q11EdgeS004G030082P03AtanH5 q11EdgeS004G030082P03AtanH4 q11EdgeS004G030082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d59adf6ee9432bb5 : q11EdgeS004G030082P03AtanH3 = N3.frac (144685092652372147737162901952451959466335611622959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanH3_exact : hsum (-q11EdgeS004G030082P03AtanDown ^ 2) 3 3 = q11EdgeS004G030082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge8 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (-38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P03AtanH3 = N3.frac (144685092652372147737162901952451959466335611622959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d59adf6ee9432bb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P03AtanH4 = N3.frac (13297838900709573783669455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eadda97a951fb675
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-38346116816348677609 : Int) * (13297838900709573783669455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-509920483891595000270926637151354228815733095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH4) = N3.frac (-509920483891595000270926637151354228815733095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-509920483891595000270926637151354228815733095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144685092652372147737162901952451959466335611622959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH4)) = N3.frac (144685092652372147737162901952451959466335611622959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144685092652372147737162901952451959466335611622959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144685092652372147737162901952451959466335611622959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH4)) = q11EdgeS004G030082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P03AtanDown ^ 2) 3 2 q11EdgeS004G030082P03AtanH4 q11EdgeS004G030082P03AtanH3 q11EdgeS004G030082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b64c75c9ae767cb3 : q11EdgeS004G030082P03AtanH2 = N3.frac (174913896476299739990097311122626546305466319730140799082625706220859625659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanH2_exact : hsum (-q11EdgeS004G030082P03AtanDown ^ 2) 2 4 = q11EdgeS004G030082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge8 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (-38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P03AtanH2 = N3.frac (174913896476299739990097311122626546305466319730140799082625706220859625659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b64c75c9ae767cb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P03AtanH3 = N3.frac (144685092652372147737162901952451959466335611622959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d59adf6ee9432bb5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-38346116816348677609 : Int) * (144685092652372147737162901952451959466335611622959 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-792587352061727729828290184477352290917212109095554282661541421946433 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH3) = N3.frac (-792587352061727729828290184477352290917212109095554282661541421946433) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-792587352061727729828290184477352290917212109095554282661541421946433 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174913896476299739990097311122626546305466319730140799082625706220859625659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH3)) = N3.frac (174913896476299739990097311122626546305466319730140799082625706220859625659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174913896476299739990097311122626546305466319730140799082625706220859625659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174913896476299739990097311122626546305466319730140799082625706220859625659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH3)) = q11EdgeS004G030082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P03AtanDown ^ 2) 2 3 q11EdgeS004G030082P03AtanH3 q11EdgeS004G030082P03AtanH2 q11EdgeS004G030082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_05bfd5bf35e53889 : q11EdgeS004G030082P03AtanH1 = N3.frac (352431153658243080686014286590082076106986754577602015738804121804680447693379545683046800929365709) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanH1_exact : hsum (-q11EdgeS004G030082P03AtanDown ^ 2) 1 5 = q11EdgeS004G030082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge8 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (-38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P03AtanH1 = N3.frac (352431153658243080686014286590082076106986754577602015738804121804680447693379545683046800929365709) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05bfd5bf35e53889
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P03AtanH2 = N3.frac (174913896476299739990097311122626546305466319730140799082625706220859625659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b64c75c9ae767cb3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-38346116816348677609 : Int) * (174913896476299739990097311122626546305466319730140799082625706220859625659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-6707268707082909164294927894022802459491611245691302457743485985807060426145070741943415169331 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH2) = N3.frac (-6707268707082909164294927894022802459491611245691302457743485985807060426145070741943415169331) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-6707268707082909164294927894022802459491611245691302457743485985807060426145070741943415169331 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352431153658243080686014286590082076106986754577602015738804121804680447693379545683046800929365709 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH2)) = N3.frac (352431153658243080686014286590082076106986754577602015738804121804680447693379545683046800929365709) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352431153658243080686014286590082076106986754577602015738804121804680447693379545683046800929365709 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352431153658243080686014286590082076106986754577602015738804121804680447693379545683046800929365709 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH2)) = q11EdgeS004G030082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P03AtanDown ^ 2) 1 4 q11EdgeS004G030082P03AtanH2 q11EdgeS004G030082P03AtanH1 q11EdgeS004G030082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8195a7d2aa56079e : q11EdgeS004G030082P03AtanH0 = N3.frac (1278200175286831852359914685856439335210065753063279430661373923446145906942563879631122351975383875734899588313752708511339) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanH0_exact : hsum (-q11EdgeS004G030082P03AtanDown ^ 2) 0 6 = q11EdgeS004G030082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge8 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (-38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P03AtanH0 = N3.frac (1278200175286831852359914685856439335210065753063279430661373923446145906942563879631122351975383875734899588313752708511339) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8195a7d2aa56079e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P03AtanH1 = N3.frac (352431153658243080686014286590082076106986754577602015738804121804680447693379545683046800929365709) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05bfd5bf35e53889
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-38346116816348677609 : Int) * (352431153658243080686014286590082076106986754577602015738804121804680447693379545683046800929365709 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-13514366187899519765304285051542583138614387186208189802458041474665955772511710552097898284350825872481812757300709781 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH1) = N3.frac (-13514366187899519765304285051542583138614387186208189802458041474665955772511710552097898284350825872481812757300709781) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-13514366187899519765304285051542583138614387186208189802458041474665955772511710552097898284350825872481812757300709781 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278200175286831852359914685856439335210065753063279430661373923446145906942563879631122351975383875734899588313752708511339 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH1)) = N3.frac (1278200175286831852359914685856439335210065753063279430661373923446145906942563879631122351975383875734899588313752708511339) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278200175286831852359914685856439335210065753063279430661373923446145906942563879631122351975383875734899588313752708511339 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278200175286831852359914685856439335210065753063279430661373923446145906942563879631122351975383875734899588313752708511339 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P03AtanDown ^ 2)) * q11EdgeS004G030082P03AtanH1)) = q11EdgeS004G030082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P03AtanDown ^ 2) 0 5 q11EdgeS004G030082P03AtanH1 q11EdgeS004G030082P03AtanH0 q11EdgeS004G030082P03AtanH1_exact hBridge33
theorem q11EdgeS004G030082P03AtanP0_exact : (q11EdgeS004G030082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G030082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58dc90afa12edb5c : q11EdgeS004G030082P03AtanP1 = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanP1_exact : (q11EdgeS004G030082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G030082P03AtanP1 = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58dc90afa12edb5c
  have hBridge2 : q11EdgeS004G030082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge10 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (38346116816348677609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P03AtanP0 * (q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38346116816348677609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (38346116816348677609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P03AtanP0 * (q11EdgeS004G030082P03AtanDown ^ 2)) = q11EdgeS004G030082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P03AtanDown ^ 2) 0 q11EdgeS004G030082P03AtanP0 q11EdgeS004G030082P03AtanP1 q11EdgeS004G030082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ff09e88d40b5431b : q11EdgeS004G030082P03AtanP2 = N3.frac (1470424674893058842507796721963017956881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanP2_exact : (q11EdgeS004G030082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G030082P03AtanP2 = N3.frac (1470424674893058842507796721963017956881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff09e88d40b5431b
  have hBridge2 : q11EdgeS004G030082P03AtanP1 = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58dc90afa12edb5c
  have hBridge3 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge10 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38346116816348677609 : Int) * (38346116816348677609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1470424674893058842507796721963017956881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P03AtanP1 * (q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (1470424674893058842507796721963017956881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1470424674893058842507796721963017956881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1470424674893058842507796721963017956881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P03AtanP1 * (q11EdgeS004G030082P03AtanDown ^ 2)) = q11EdgeS004G030082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P03AtanDown ^ 2) 1 q11EdgeS004G030082P03AtanP1 q11EdgeS004G030082P03AtanP2 q11EdgeS004G030082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a7075457ac07af09 : q11EdgeS004G030082P03AtanP3 = N3.frac (56385076353090760842222033579077685531336579898525332177529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanP3_exact : (q11EdgeS004G030082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G030082P03AtanP3 = N3.frac (56385076353090760842222033579077685531336579898525332177529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7075457ac07af09
  have hBridge2 : q11EdgeS004G030082P03AtanP2 = N3.frac (1470424674893058842507796721963017956881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff09e88d40b5431b
  have hBridge3 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge10 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1470424674893058842507796721963017956881 : Int) * (38346116816348677609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (56385076353090760842222033579077685531336579898525332177529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P03AtanP2 * (q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (56385076353090760842222033579077685531336579898525332177529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56385076353090760842222033579077685531336579898525332177529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (56385076353090760842222033579077685531336579898525332177529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P03AtanP2 * (q11EdgeS004G030082P03AtanDown ^ 2)) = q11EdgeS004G030082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P03AtanDown ^ 2) 2 q11EdgeS004G030082P03AtanP2 q11EdgeS004G030082P03AtanP3 q11EdgeS004G030082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e4d161f4b41f39b3 : q11EdgeS004G030082P03AtanP4 = N3.frac (2162148724534357791512242770882844307839016041219090147067985959677255575248161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanP4_exact : (q11EdgeS004G030082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G030082P03AtanP4 = N3.frac (2162148724534357791512242770882844307839016041219090147067985959677255575248161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4d161f4b41f39b3
  have hBridge2 : q11EdgeS004G030082P03AtanP3 = N3.frac (56385076353090760842222033579077685531336579898525332177529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7075457ac07af09
  have hBridge3 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge10 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56385076353090760842222033579077685531336579898525332177529 : Int) * (38346116816348677609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2162148724534357791512242770882844307839016041219090147067985959677255575248161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P03AtanP3 * (q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (2162148724534357791512242770882844307839016041219090147067985959677255575248161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2162148724534357791512242770882844307839016041219090147067985959677255575248161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2162148724534357791512242770882844307839016041219090147067985959677255575248161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P03AtanP3 * (q11EdgeS004G030082P03AtanDown ^ 2)) = q11EdgeS004G030082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P03AtanDown ^ 2) 3 q11EdgeS004G030082P03AtanP3 q11EdgeS004G030082P03AtanP4 q11EdgeS004G030082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c5d8e3dc22a69e5d : q11EdgeS004G030082P03AtanP5 = N3.frac (82910007565313781926441274099520080582314538611461669898868527301267031651619095780834824359127049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanP5_exact : (q11EdgeS004G030082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G030082P03AtanP5 = N3.frac (82910007565313781926441274099520080582314538611461669898868527301267031651619095780834824359127049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5d8e3dc22a69e5d
  have hBridge2 : q11EdgeS004G030082P03AtanP4 = N3.frac (2162148724534357791512242770882844307839016041219090147067985959677255575248161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4d161f4b41f39b3
  have hBridge3 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge10 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2162148724534357791512242770882844307839016041219090147067985959677255575248161 : Int) * (38346116816348677609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (82910007565313781926441274099520080582314538611461669898868527301267031651619095780834824359127049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P03AtanP4 * (q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (82910007565313781926441274099520080582314538611461669898868527301267031651619095780834824359127049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82910007565313781926441274099520080582314538611461669898868527301267031651619095780834824359127049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (82910007565313781926441274099520080582314538611461669898868527301267031651619095780834824359127049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P03AtanP4 * (q11EdgeS004G030082P03AtanDown ^ 2)) = q11EdgeS004G030082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P03AtanDown ^ 2) 4 q11EdgeS004G030082P03AtanP4 q11EdgeS004G030082P03AtanP5 q11EdgeS004G030082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_712ddf9c92b73572 : q11EdgeS004G030082P03AtanP6 = N3.frac (3179276835343874894646112136600931176879100890995180391457426089175755570427312273614998776171531631320831360772545841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanP6_exact : (q11EdgeS004G030082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G030082P03AtanP6 = N3.frac (3179276835343874894646112136600931176879100890995180391457426089175755570427312273614998776171531631320831360772545841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_712ddf9c92b73572
  have hBridge2 : q11EdgeS004G030082P03AtanP5 = N3.frac (82910007565313781926441274099520080582314538611461669898868527301267031651619095780834824359127049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5d8e3dc22a69e5d
  have hBridge3 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6192424147 : Int) * (-6192424147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38346116816348677609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P03AtanDown ^ 2) = (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanDown) := pow_two q11EdgeS004G030082P03AtanDown
  have hBridge10 : (q11EdgeS004G030082P03AtanDown ^ 2) = N3.frac (38346116816348677609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82910007565313781926441274099520080582314538611461669898868527301267031651619095780834824359127049 : Int) * (38346116816348677609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3179276835343874894646112136600931176879100890995180391457426089175755570427312273614998776171531631320831360772545841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P03AtanP5 * (q11EdgeS004G030082P03AtanDown ^ 2)) = N3.frac (3179276835343874894646112136600931176879100890995180391457426089175755570427312273614998776171531631320831360772545841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3179276835343874894646112136600931176879100890995180391457426089175755570427312273614998776171531631320831360772545841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3179276835343874894646112136600931176879100890995180391457426089175755570427312273614998776171531631320831360772545841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P03AtanP5 * (q11EdgeS004G030082P03AtanDown ^ 2)) = q11EdgeS004G030082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P03AtanDown ^ 2) 5 q11EdgeS004G030082P03AtanP5 q11EdgeS004G030082P03AtanP6 q11EdgeS004G030082P03AtanP5_exact hBridge19
def q11EdgeS004G030082P03AtanSeries : QI := ⟨((-9568838425403009503880220056145861321380749544410069729888756423484031485242019795726351605310244713569759338699946168155109556566015209411700558649908319713 : Rat) / (495 * 2 ^ 520)), ((-9568838423857743971473803900112697128115490499472811406483919162642028810806130614432486157296160355624791647196711875026117872010632811732210270802672036383 : Rat) / (495 * 2 ^ 520))⟩
def q11EdgeS004G030082P03AtanShifted : QI := ⟨((103355753497472372647308881043406295997726386630870239601444802684299639277375931525671037375562119195864919921326938106915672912001100487928050950065322322637131146166729199 : Rat) / (47206878662109375 * 2 ^ 520)), ((103355753497619740652499296766912793390163680588838942217628944081549573546638342537122976709087300416000160590822229272790714160477584205850612402919208560036576877520684561 : Rat) / (47206878662109375 * 2 ^ 520))⟩
def q11EdgeS004G030082P03AtanPositive : QI := ⟨((151164828683264840995555303539300376466203712970852558418500532035731933642204532766268297441460912237699584749813519017431584910508482776645033442999636980001718943711689199 : Rat) / (47206878662109375 * 2 ^ 520)), ((151164828683412209001555883438261168971469271378786091824858292339377526446864058391324029889596250410168434767159471462201470613306537612142376166848629852181863485644015121 : Rat) / (47206878662109375 * 2 ^ 520))⟩
def q11EdgeS004G030082P03AtanValue : QI := ⟨((32055132289 : Rat) / 34359738368), ((512882116625 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7d10fdfad2e2bad1 : q11EdgeS004G030082P03AtanSeries.lo = N3.frac (-9568838425403009503880220056145861321380749544410069729888756423484031485242019795726351605310244713569759338699946168155109556566015209411700558649908319713) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb94e5d79cfb05c5 : q11EdgeS004G030082P03AtanSeries.hi = N3.frac (-9568838423857743971473803900112697128115490499472811406483919162642028810806130614432486157296160355624791647196711875026117872010632811732210270802672036383) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanSeries_exact : atser q11EdgeS004G030082P03AtanRatio = q11EdgeS004G030082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082P03AtanRatio q11EdgeS004G030082P03AtanDown q11EdgeS004G030082P03AtanUp q11EdgeS004G030082P03AtanH0 q11EdgeS004G030082P03AtanP6 q11EdgeS004G030082P03AtanSeries
    q11EdgeS004G030082P03AtanDown_exact q11EdgeS004G030082P03AtanUp_exact q11EdgeS004G030082P03AtanH0_exact q11EdgeS004G030082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P03AtanDown = N3.frac (-6192424147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P03AtanUp = N3.frac (-3096212073) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G030082P03AtanH0 = N3.frac (1278200175286831852359914685856439335210065753063279430661373923446145906942563879631122351975383875734899588313752708511339) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8195a7d2aa56079e
  have hBridge7 : q11EdgeS004G030082P03AtanP6 = N3.frac (3179276835343874894646112136600931176879100890995180391457426089175755570427312273614998776171531631320831360772545841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_712ddf9c92b73572
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6192424147 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6192424146 rfl
  have hBridge11 : q11EdgeS004G030082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-6192424147 : Int) * (1278200175286831852359914685856439335210065753063279430661373923446145906942563879631122351975383875734899588313752708511339 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-7915157630145810213682274635557334314795438486726790765435904063744043368236347510317763505083800261695239581294441284372268046902833 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanH0) = N3.frac (-7915157630145810213682274635557334314795438486726790765435904063744043368236347510317763505083800261695239581294441284372268046902833) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G030082P03AtanDown) = N3.frac (6192424147) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6192424147) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6192424147 : Int) * (3179276835343874894646112136600931176879100890995180391457426089175755570427312273614998776171531631320831360772545841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19687430645181153946153665814357368722391272457047769916681877837079724121283847631442989402940040687765417622562781440472822627 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G030082P03AtanDown) * q11EdgeS004G030082P03AtanP6) = N3.frac (19687430645181153946153665814357368722391272457047769916681877837079724121283847631442989402940040687765417622562781440472822627) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19687430645181153946153665814357368722391272457047769916681877837079724121283847631442989402940040687765417622562781440472822627 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1514417741937011842011820447258259132491636342849828455129375218236901855483372894726383800226156975981955201735598572344063279 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G030082P03AtanDown) * q11EdgeS004G030082P03AtanP6) / (13 : Rat)) = N3.frac (1514417741937011842011820447258259132491636342849828455129375218236901855483372894726383800226156975981955201735598572344063279) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt33 : ((-7915157630145810213682274635557334314795438486726790765435904063744043368236347510317763505083800261695239581294441284372268046902833 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (1514417741937011842011820447258259132491636342849828455129375218236901855483372894726383800226156975981955201735598572344063279 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (-9568838425403009503880220056145861321380749544410069729888756423484031485242019795726351605310244713569759338699946168155109556566015209411700558649908319713 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanH0) - (((-q11EdgeS004G030082P03AtanDown) * q11EdgeS004G030082P03AtanP6) / (13 : Rat))) = N3.frac (-9568838425403009503880220056145861321380749544410069729888756423484031485242019795726351605310244713569759338699946168155109556566015209411700558649908319713) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt38 : ((-7915157630145810213682274635557334314795438486726790765435904063744043368236347510317763505083800261695239581294441284372268046902833 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (1514417741937011842011820447258259132491636342849828455129375218236901855483372894726383800226156975981955201735598572344063279 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (-9568838425403009503880220054646587756863107820818367487103079882317311505820689625148270139255711876641220172920826205931214150343879559693457972029285673503 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanH0) + (((-q11EdgeS004G030082P03AtanDown) * q11EdgeS004G030082P03AtanP6) / (13 : Rat))) = N3.frac (-9568838425403009503880220054646587756863107820818367487103079882317311505820689625148270139255711876641220172920826205931214150343879559693457972029285673503) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-3096212073 : Int) * 1099511627776 - (-6192424147 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G030082P03AtanUp - q11EdgeS004G030082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt48 : ((-9568838425403009503880220054646587756863107820818367487103079882317311505820689625148270139255711876641220172920826205931214150343879559693457972029285673503 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 520 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (-9568838423857743971473803900112697128115490499472811406483919162642028810806130614432486157296160355624791647196711875026117872010632811732210270802672036383 : Int) * ((495 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanH0) + (((-q11EdgeS004G030082P03AtanDown) * q11EdgeS004G030082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P03AtanUp - q11EdgeS004G030082P03AtanDown)) = N3.frac (-9568838423857743971473803900112697128115490499472811406483919162642028810806130614432486157296160355624791647196711875026117872010632811732210270802672036383) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G030082P03AtanSeries.lo = N3.frac (-9568838425403009503880220056145861321380749544410069729888756423484031485242019795726351605310244713569759338699946168155109556566015209411700558649908319713) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d10fdfad2e2bad1
  have hBridge53 : q11EdgeS004G030082P03AtanSeries.hi = N3.frac (-9568838423857743971473803900112697128115490499472811406483919162642028810806130614432486157296160355624791647196711875026117872010632811732210270802672036383) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb94e5d79cfb05c5
  have hInt54 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt56 : (-9568838425403009503880220056145861321380749544410069729888756423484031485242019795726351605310244713569759338699946168155109556566015209411700558649908319713 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (-9568838425403009503880220056145861321380749544410069729888756423484031485242019795726351605310244713569759338699946168155109556566015209411700558649908319713 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanH0) - (((-q11EdgeS004G030082P03AtanDown) * q11EdgeS004G030082P03AtanP6) / (13 : Rat))) = q11EdgeS004G030082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt60 : (-9568838423857743971473803900112697128115490499472811406483919162642028810806130614432486157296160355624791647196711875026117872010632811732210270802672036383 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (-9568838423857743971473803900112697128115490499472811406483919162642028810806130614432486157296160355624791647196711875026117872010632811732210270802672036383 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G030082P03AtanDown * q11EdgeS004G030082P03AtanH0) + (((-q11EdgeS004G030082P03AtanDown) * q11EdgeS004G030082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P03AtanUp - q11EdgeS004G030082P03AtanDown)) = q11EdgeS004G030082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4a1fba789d5747c5 : q11EdgeS004G030082P03AtanShifted.lo = N3.frac (103355753497472372647308881043406295997726386630870239601444802684299639277375931525671037375562119195864919921326938106915672912001100487928050950065322322637131146166729199) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddb17f80e695cd48 : q11EdgeS004G030082P03AtanShifted.hi = N3.frac (103355753497619740652499296766912793390163680588838942217628944081549573546638342537122976709087300416000160590822229272790714160477584205850612402919208560036576877520684561) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanShifted_exact : atanS q11EdgeS004G030082P03AtanReduced = q11EdgeS004G030082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082P03AtanReduced q11EdgeS004G030082P03AtanRatio q11EdgeS004G030082P03AtanIndex q11EdgeS004G030082P03AtanSeries q11EdgeS004G030082P03AtanShifted
    q11EdgeS004G030082P03AtanIndex_exact q11EdgeS004G030082P03AtanRatio_exact q11EdgeS004G030082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082P03AtanSeries.lo = N3.frac (-9568838425403009503880220056145861321380749544410069729888756423484031485242019795726351605310244713569759338699946168155109556566015209411700558649908319713) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d10fdfad2e2bad1
  have hBridge9 : q11EdgeS004G030082P03AtanSeries.hi = N3.frac (-9568838423857743971473803900112697128115490499472811406483919162642028810806130614432486157296160355624791647196711875026117872010632811732210270802672036383) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb94e5d79cfb05c5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt12 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt13 : ((643501108793284386802 : Int) * ((495 * 2 ^ 520 : Nat) : Int) + (-9568838425403009503880220056145861321380749544410069729888756423484031485242019795726351605310244713569759338699946168155109556566015209411700558649908319713 : Int) * 1000000000000000000000) * (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) = (103355753497472372647308881043406295997726386630870239601444802684299639277375931525671037375562119195864919921326938106915672912001100487928050950065322322637131146166729199 : Int) * 1000000000000000000000 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G030082P03AtanSeries.lo) = N3.frac (103355753497472372647308881043406295997726386630870239601444802684299639277375931525671037375562119195864919921326938106915672912001100487928050950065322322637131146166729199) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt17 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt18 : ((643501108793284386803 : Int) * ((495 * 2 ^ 520 : Nat) : Int) + (-9568838423857743971473803900112697128115490499472811406483919162642028810806130614432486157296160355624791647196711875026117872010632811732210270802672036383 : Int) * 1000000000000000000000) * (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) = (103355753497619740652499296766912793390163680588838942217628944081549573546638342537122976709087300416000160590822229272790714160477584205850612402919208560036576877520684561 : Int) * 1000000000000000000000 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G030082P03AtanSeries.hi) = N3.frac (103355753497619740652499296766912793390163680588838942217628944081549573546638342537122976709087300416000160590822229272790714160477584205850612402919208560036576877520684561) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082P03AtanShifted.lo = N3.frac (103355753497472372647308881043406295997726386630870239601444802684299639277375931525671037375562119195864919921326938106915672912001100487928050950065322322637131146166729199) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a1fba789d5747c5
  have hBridge21 : q11EdgeS004G030082P03AtanShifted.hi = N3.frac (103355753497619740652499296766912793390163680588838942217628944081549573546638342537122976709087300416000160590822229272790714160477584205850612402919208560036576877520684561) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddb17f80e695cd48
  have hInt22 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt23 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt24 : (103355753497472372647308881043406295997726386630870239601444802684299639277375931525671037375562119195864919921326938106915672912001100487928050950065322322637131146166729199 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) = (103355753497472372647308881043406295997726386630870239601444802684299639277375931525671037375562119195864919921326938106915672912001100487928050950065322322637131146166729199 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G030082P03AtanSeries.lo) = q11EdgeS004G030082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt27 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt28 : (103355753497619740652499296766912793390163680588838942217628944081549573546638342537122976709087300416000160590822229272790714160477584205850612402919208560036576877520684561 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) = (103355753497619740652499296766912793390163680588838942217628944081549573546638342537122976709087300416000160590822229272790714160477584205850612402919208560036576877520684561 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G030082P03AtanSeries.hi) = q11EdgeS004G030082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5203789ebe1cceb4 : q11EdgeS004G030082P03AtanPositive.lo = N3.frac (151164828683264840995555303539300376466203712970852558418500532035731933642204532766268297441460912237699584749813519017431584910508482776645033442999636980001718943711689199) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6f9d46a6f53ae1b : q11EdgeS004G030082P03AtanPositive.hi = N3.frac (151164828683412209001555883438261168971469271378786091824858292339377526446864058391324029889596250410168434767159471462201470613306537612142376166848629852181863485644015121) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P03AtanPositive_exact : atanP q11EdgeS004G030082P03AtanMagnitude = q11EdgeS004G030082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082P03AtanMagnitude q11EdgeS004G030082P03AtanReduced q11EdgeS004G030082P03AtanShifted q11EdgeS004G030082P03AtanPositive
    q11EdgeS004G030082P03AtanReduced_exact q11EdgeS004G030082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P03AtanMagnitude = N3.frac (1973652245979615962631) (1462944169637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1462944169637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1462944169637499999999 rfl
  have hInt7 : (1 : Int) * 1462944169637500000000 < (1973652245979615962631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510708076342115962630 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G030082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G030082P03AtanShifted.lo = N3.frac (103355753497472372647308881043406295997726386630870239601444802684299639277375931525671037375562119195864919921326938106915672912001100487928050950065322322637131146166729199) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a1fba789d5747c5
  have hBridge24 : q11EdgeS004G030082P03AtanShifted.hi = N3.frac (103355753497619740652499296766912793390163680588838942217628944081549573546638342537122976709087300416000160590822229272790714160477584205850612402919208560036576877520684561) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddb17f80e695cd48
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt32 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt33 : ((157079632679489661923 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) - (103355753497619740652499296766912793390163680588838942217628944081549573546638342537122976709087300416000160590822229272790714160477584205850612402919208560036576877520684561 : Int) * 100000000000000000000) * (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) = (151164828683264840995555303539300376466203712970852558418500532035731933642204532766268297441460912237699584749813519017431584910508482776645033442999636980001718943711689199 : Int) * 100000000000000000000 * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082P03AtanShifted.hi) = N3.frac (151164828683264840995555303539300376466203712970852558418500532035731933642204532766268297441460912237699584749813519017431584910508482776645033442999636980001718943711689199) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt42 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt43 : ((314159265358979323847 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) - (103355753497472372647308881043406295997726386630870239601444802684299639277375931525671037375562119195864919921326938106915672912001100487928050950065322322637131146166729199 : Int) * 200000000000000000000) * (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) = (151164828683412209001555883438261168971469271378786091824858292339377526446864058391324029889596250410168434767159471462201470613306537612142376166848629852181863485644015121 : Int) * 200000000000000000000 * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082P03AtanShifted.lo) = N3.frac (151164828683412209001555883438261168971469271378786091824858292339377526446864058391324029889596250410168434767159471462201470613306537612142376166848629852181863485644015121) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G030082P03AtanPositive.lo = N3.frac (151164828683264840995555303539300376466203712970852558418500532035731933642204532766268297441460912237699584749813519017431584910508482776645033442999636980001718943711689199) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5203789ebe1cceb4
  have hBridge46 : q11EdgeS004G030082P03AtanPositive.hi = N3.frac (151164828683412209001555883438261168971469271378786091824858292339377526446864058391324029889596250410168434767159471462201470613306537612142376166848629852181863485644015121) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6f9d46a6f53ae1b
  have hInt47 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt48 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt49 : (151164828683264840995555303539300376466203712970852558418500532035731933642204532766268297441460912237699584749813519017431584910508482776645033442999636980001718943711689199 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) = (151164828683264840995555303539300376466203712970852558418500532035731933642204532766268297441460912237699584749813519017431584910508482776645033442999636980001718943711689199 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082P03AtanShifted.hi) = q11EdgeS004G030082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt52 : (((47206878662109375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt53 : (151164828683412209001555883438261168971469271378786091824858292339377526446864058391324029889596250410168434767159471462201470613306537612142376166848629852181863485644015121 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) = (151164828683412209001555883438261168971469271378786091824858292339377526446864058391324029889596250410168434767159471462201470613306537612142376166848629852181863485644015121 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082P03AtanShifted.lo) = q11EdgeS004G030082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G030082P03AtanValue_exact : atanI q11EdgeS004G030082P03AtanArgument = q11EdgeS004G030082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082P03AtanArgument q11EdgeS004G030082P03AtanMagnitude q11EdgeS004G030082P03AtanPositive q11EdgeS004G030082P03AtanValue
    q11EdgeS004G030082P03AtanMagnitude_exact q11EdgeS004G030082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P03AtanArgument = N3.frac (1973652245979615962631) (1462944169637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1462944169637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1462944169637499999999 rfl
  have hInt7 : (0 : Int) * 1462944169637500000000 ≤ (1973652245979615962631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1973652245979615962631 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P03AtanPositive.lo = N3.frac (151164828683264840995555303539300376466203712970852558418500532035731933642204532766268297441460912237699584749813519017431584910508482776645033442999636980001718943711689199) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5203789ebe1cceb4
  have hBridge10 : q11EdgeS004G030082P03AtanPositive.hi = N3.frac (151164828683412209001555883438261168971469271378786091824858292339377526446864058391324029889596250410168434767159471462201470613306537612142376166848629852181863485644015121) (((47206878662109375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6f9d46a6f53ae1b
  have hInt11 : 0 < ((47206878662109375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt12 : (1025764233248 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) ≤ (151164828683264840995555303539300376466203712970852558418500532035731933642204532766268297441460912237699584749813519017431584910508482776645033442999636980001718943711689199 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42066357413161731375707706864413036537389173690064448755526500022435666280928465325046974884307760468456518147340494947449348440824144548914789735498979078494710431087591424 rfl
  have hInt13 : (151164828683264840995555303539300376466203712970852558418500532035731933642204532766268297441460912237699584749813519017431584910508482776645033442999636980001718943711689199 : Int) * 1099511627776 < ((1025764233248 : Int)+1) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 119966477677697291189945183128553121497334607589067258323896422698322956641102925141674894685824495310512372716973728567506905758197182407224972380175132921505289568912408575 rfl
  have hBridge14 : (rdn q11EdgeS004G030082P03AtanPositive.lo) = N3.frac (1025764233248) 1099511627776 := root129_rdn_cert (1025764233248 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((47206878662109375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 47206878662109375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 47206878662109374)
  have hInt16 : ((1025764233250 : Int)-1) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) < (151164828683412209001555883438261168971469271378786091824858292339377526446864058391324029889596250410168434767159471462201470613306537612142376166848629852181863485644015121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42066358482103649116381395138962054759267740450627840547105348961345260827909309627552275273629815916341635157050038261452124225994022414530836528837098285468273363067600895 rfl
  have hInt17 : (151164828683412209001555883438261168971469271378786091824858292339377526446864058391324029889596250410168434767159471462201470613306537612142376166848629852181863485644015121 : Int) * 1099511627776 ≤ (1025764233250 : Int) * ((47206878662109375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 119966476608755373449271494854004103275456040828503866532317573759413362094122080839169594296502439862627255707264185253504129973027304541608925586837013714531726636932399104 rfl
  have hBridge18 : (rup q11EdgeS004G030082P03AtanPositive.hi) = N3.frac (1025764233250) 1099511627776 := root129_rup_cert (1025764233250 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082P03AtanValue.lo = N3.frac (32055132289) (34359738368) := rfl
  have hBridge20 : q11EdgeS004G030082P03AtanValue.hi = N3.frac (512882116625) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1025764233248 : Int) * 34359738368 = (32055132289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082P03AtanPositive.lo) = q11EdgeS004G030082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1025764233250 : Int) * 549755813888 = (512882116625 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082P03AtanPositive.hi) = q11EdgeS004G030082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082P03 : EV := ⟨⟨((186030961951 : Rat) / 1099511627776), ((186030961955 : Rat) / 1099511627776)⟩, ⟨((243886528577 : Rat) / 549755813888), ((487773057155 : Rat) / 1099511627776)⟩, ⟨((32055132289 : Rat) / 34359738368), ((512882116625 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G030082P03AtU_exact : edge q11EdgeS004G030082P03U q11EdgeS004G030082Y = q11EdgeS004G030082P03 := by
  refine q11Edge082_exact q11EdgeS004G030082P03U q11EdgeS004G030082Y q11EdgeS004G030082P03LogArgument q11EdgeS004G030082P03AtanArgument q11EdgeS004G030082P03LogValue q11EdgeS004G030082P03AtanValue q11EdgeS004G030082P03
    q11EdgeS004G030082P03LogArgument_exact q11EdgeS004G030082P03AtanArgument_exact q11EdgeS004G030082P03LogValue_exact q11EdgeS004G030082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P03U = N3.frac (1973652245979615962631) (1576493490738369501250) := rfl
  have hBridge5 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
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
  have hInt17 : 0 < (1576493490738369501250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576493490738369501249 rfl
  have hInt18 : (0 : Int) * 1576493490738369501250 ≤ (1973652245979615962631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1973652245979615962631 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082P03LogValue.lo = N3.frac (243886528577) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G030082P03LogValue.hi = N3.frac (487773057155) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (243886528577 : Int) * (549755813888 : Int) = (243886528577 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.lo) = N3.frac (243886528577) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (487773057155 : Int) * (1099511627776 : Int) = (487773057155 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.hi) = N3.frac (487773057155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082P03AtanValue.lo = N3.frac (32055132289) (34359738368) := rfl
  have hBridge37 : q11EdgeS004G030082P03AtanValue.hi = N3.frac (512882116625) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((243886528577 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-305869285311 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.lo) - (1 : Rat)) = N3.frac (-305869285311) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1576493490738369501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (866686462090006515229770383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1973652245979615962631 : Int) * (-305869285311 : Int) * (866686462090006515229770383360000 : Int) = (-603679601930235107564191253213241 : Int) * 1576493490738369501250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.lo) - (1 : Rat))) = N3.frac (-603679601930235107564191253213241) (866686462090006515229770383360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (338549399253908795011629056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (32055132289 : Int) * (338549399253908795011629056 : Int) = (293092930557195747970234375 : Int) * 1261194792590695601 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082P03AtanValue.lo) = N3.frac (293092930557195747970234375) (338549399253908795011629056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (866686462090006515229770383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (338549399253908795011629056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (866686462090006515229770383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-603679601930235107564191253213241 : Int) * 338549399253908795011629056 + (293092930557195747970234375 : Int) * 866686462090006515229770383360000) * (866686462090006515229770383360000 : Int) = (146638300296186007239608746786759 : Int) * 866686462090006515229770383360000 * 338549399253908795011629056 := rfl
  have hBridge57 : ((q11EdgeS004G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P03AtanValue.lo)) = N3.frac (146638300296186007239608746786759) (866686462090006515229770383360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((487773057155 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-611738570621 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.hi) - (1 : Rat)) = N3.frac (-611738570621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1576493490738369501250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1973652245979615962631 : Int) * (-611738570621 : Int) * (1733372924180013030459540766720000 : Int) = (-1207359203858496562882402890463851 : Int) * 1576493490738369501250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1207359203858496562882402890463851) (1733372924180013030459540766720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (512882116625 : Int) * (5416790388062540720186064896 : Int) = (4689486888924275368583984375 : Int) * 1261194792590695601 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082P03AtanValue.hi) = N3.frac (4689486888924275368583984375) (5416790388062540720186064896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1207359203858496562882402890463851 : Int) * 5416790388062540720186064896 + (4689486888924275368583984375 : Int) * 1733372924180013030459540766720000) * (1733372924180013030459540766720000 : Int) = (293276600597271555064472109536149 : Int) * 1733372924180013030459540766720000 * 5416790388062540720186064896 := rfl
  have hBridge77 : ((q11EdgeS004G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P03AtanValue.hi)) = N3.frac (293276600597271555064472109536149) (1733372924180013030459540766720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (866686462090006515229770383360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (186030961951 : Int) * 866686462090006515229770383360000 ≤ (146638300296186007239608746786759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 452573772444817431565954118057984 rfl
  have hInt80 : (146638300296186007239608746786759 : Int) * 1099511627776 < ((186030961951 : Int)+1) * 866686462090006515229770383360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414112689645189083663816265302015 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P03AtanValue.lo))) = N3.frac (186030961951) 1099511627776 := root129_rdn_cert (186030961951 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1733372924180013030459540766720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((186030961955 : Int)-1) * 1733372924180013030459540766720000 < (293276600597271555064472109536149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092130616597474272243449933594623 rfl
  have hInt84 : (293276600597271555064472109536149 : Int) * 1099511627776 ≤ (186030961955 : Int) * 1733372924180013030459540766720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 641242307582538758216090833125376 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P03AtanValue.hi))) = N3.frac (186030961955) 1099511627776 := root129_rup_cert (186030961955 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082P03.g.lo = N3.frac (186030961951) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (186030961951 : Int) * 1099511627776 = (186030961951 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P03AtanValue.lo))) = q11EdgeS004G030082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082P03.g.hi = N3.frac (186030961955) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (186030961955 : Int) * 1099511627776 = (186030961955 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P03AtanValue.hi))) = q11EdgeS004G030082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082P03.l.lo = N3.frac (243886528577) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (243886528577 : Int) * 549755813888 = (243886528577 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.lo) = q11EdgeS004G030082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082P03.l.hi = N3.frac (487773057155) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (487773057155 : Int) * 1099511627776 = (487773057155 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P03LogValue.hi) = q11EdgeS004G030082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082P03.a.lo = N3.frac (32055132289) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (32055132289 : Int) * 34359738368 = (32055132289 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS004G030082P03AtanValue.lo = q11EdgeS004G030082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082P03.a.hi = N3.frac (512882116625) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (512882116625 : Int) * 549755813888 = (512882116625 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G030082P03AtanValue.hi = q11EdgeS004G030082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082P03_exact : edge (q11EdgeS004G030082X - pinnedEdge 3) q11EdgeS004G030082Y = q11EdgeS004G030082P03 := by
  rw [q11EdgeS004G030082P03U_exact]
  exact q11EdgeS004G030082P03AtU_exact

end Li2Lean.P0.Q11Data
end
