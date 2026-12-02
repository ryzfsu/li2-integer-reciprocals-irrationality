/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G020.Coordinates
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
def q11EdgeS000G020082P01U : Rat := ((5078175343662997718287 : Rat) / 2500618157534277002500)
def q11EdgeS000G020082P01LogArgument : Rat := ((25795969020800560052405798169335768214214369 : Rat) / 6253091169790122195923520700400385006250000)
def q11EdgeS000G020082P01AtanArgument : Rat := ((5078175343662997718287 : Rat) / 90023329275000000000)
theorem q11EdgeS000G020082P01U_exact : q11EdgeS000G020082X - pinnedEdge 1 = q11EdgeS000G020082P01U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 32 - (12 : Int) * 5001236315068554005000) * (2500618157534277002500 : Int) = (5078175343662997718287 : Int) * 5001236315068554005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G020082X - pinnedEdge 1) = N3.frac (5078175343662997718287) (2500618157534277002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082P01U = N3.frac (5078175343662997718287) (2500618157534277002500) := rfl
  have hInt9 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5078175343662997718287 : Int) * 2500618157534277002500 = (5078175343662997718287 : Int) * 2500618157534277002500 := rfl
  have hBridge12 : (q11EdgeS000G020082X - pinnedEdge 1) = q11EdgeS000G020082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082P01LogArgument_exact : q11EdgeS000G020082P01U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082P01LogArgument := by
  have hBridge1 : q11EdgeS000G020082P01U = N3.frac (5078175343662997718287) (2500618157534277002500) := rfl
  have hInt2 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5078175343662997718287 : Int) * (5078175343662997718287 : Int) * (6253091169790122195923520700400385006250000 : Int) = (25787864820986804980380173169335768214214369 : Int) * 2500618157534277002500 * 2500618157534277002500 := rfl
  have hBridge6 : (q11EdgeS000G020082P01U * q11EdgeS000G020082P01U) = N3.frac (25787864820986804980380173169335768214214369) (6253091169790122195923520700400385006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01U ^ 2) = (q11EdgeS000G020082P01U * q11EdgeS000G020082P01U) := pow_two q11EdgeS000G020082P01U
  have hBridge8 : (q11EdgeS000G020082P01U ^ 2) = N3.frac (25787864820986804980380173169335768214214369) (6253091169790122195923520700400385006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt10 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009331710000000 : Int) * (36009331710000000 : Int) * (1000494587166419551347763312064061601 : Int) = (1296671970200811524100000000000000 : Int) * 1000247263013710801 * 1000247263013710801 := rfl
  have hBridge14 : (q11EdgeS000G020082Y * q11EdgeS000G020082Y) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G020082Y ^ 2) = (q11EdgeS000G020082Y * q11EdgeS000G020082Y) := pow_two q11EdgeS000G020082Y
  have hBridge16 : (q11EdgeS000G020082Y ^ 2) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := hBridge15.trans hBridge14
  have hInt17 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25787864820986804980380173169335768214214369 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 6253091169790122195923520700400385006250000) * (6253091169790122195923520700400385006250000 : Int) = (25795969020800560052405798169335768214214369 : Int) * 6253091169790122195923520700400385006250000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082P01U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (25795969020800560052405798169335768214214369) (6253091169790122195923520700400385006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082P01LogArgument = N3.frac (25795969020800560052405798169335768214214369) (6253091169790122195923520700400385006250000) := rfl
  have hInt23 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25795969020800560052405798169335768214214369 : Int) * 6253091169790122195923520700400385006250000 = (25795969020800560052405798169335768214214369 : Int) * 6253091169790122195923520700400385006250000 := rfl
  have hBridge26 : ((q11EdgeS000G020082P01U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082P01AtanArgument_exact : q11EdgeS000G020082P01U / q11EdgeS000G020082Y = q11EdgeS000G020082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G020082P01U = N3.frac (5078175343662997718287) (2500618157534277002500) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90023329275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5078175343662997718287 : Int) * 1000247263013710801 * (90023329275000000000 : Int) = (5078175343662997718287 : Int) * 2500618157534277002500 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082P01U / q11EdgeS000G020082Y) = N3.frac (5078175343662997718287) (90023329275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082P01AtanArgument = N3.frac (5078175343662997718287) (90023329275000000000) := rfl
  have hInt10 : (90023329275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (90023329275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5078175343662997718287 : Int) * 90023329275000000000 = (5078175343662997718287 : Int) * 90023329275000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082P01U / q11EdgeS000G020082Y) = q11EdgeS000G020082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082P01LogK : Int := 2
def q11EdgeS000G020082P01LogDown : Rat := ((70872367157 : Rat) / 68719476736)
def q11EdgeS000G020082P01LogUp : Rat := ((1133957874513 : Rat) / 1099511627776)
def q11EdgeS000G020082P01LogY : Rat := ((2152890421 : Rat) / 139591843893)
theorem q11EdgeS000G020082P01LogK_exact : logRed q11EdgeS000G020082P01LogArgument = q11EdgeS000G020082P01LogK := by
  have hBridge1 : q11EdgeS000G020082P01LogArgument = N3.frac (25795969020800560052405798169335768214214369) (6253091169790122195923520700400385006250000) := rfl
  have hInt2 : (6253091169790122195923520700400385006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (663096844990232094305451019275127670275729 : Int) * 25795969020800560052405798169335768214214369 + (-2735483172514296693618189182232679557288375 : Int) * 6253091169790122195923520700400385006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082P01LogArgument.num = (25795969020800560052405798169335768214214369 : Int) ∧ q11EdgeS000G020082P01LogArgument.den = (6253091169790122195923520700400385006250000 : Nat) := N3.canonical hInt2 (663096844990232094305451019275127670275729) (-2735483172514296693618189182232679557288375) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25795969020800560052405798169335768214214369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25795969020800560052405798169335768214214369 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25795969020800560052405798169335768214214369 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6253091169790122195923520700400385006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6253091169790122195923520700400385006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6253091169790122195923520700400385006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25795969020800560052405798169335768214214369 : Int) * 1 * (25012364679160488783694082801601540025000000 : Int) = (25795969020800560052405798169335768214214369 : Int) * 6253091169790122195923520700400385006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082P01LogArgument / pow2z (2 : Int)) = N3.frac (25795969020800560052405798169335768214214369) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25795969020800560052405798169335768214214369 : Int) * 3 ≤ (4 : Int) * 25012364679160488783694082801601540025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22661551654240274977558936698398855457356893 rfl
  have hBridge42 : (q11EdgeS000G020082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt45 : (2 : Int) * 25012364679160488783694082801601540025000000 ≤ (25795969020800560052405798169335768214214369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27363177704080702589829228904804224592643107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G020082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G020082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25795969020800560052405798169335768214214369 : Int) - (Nat.log2 6253091169790122195923520700400385006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G020082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G020082P01LogDown_exact : rdn (q11EdgeS000G020082P01LogArgument / pow2z q11EdgeS000G020082P01LogK) = q11EdgeS000G020082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G020082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P01LogArgument = N3.frac (25795969020800560052405798169335768214214369) (6253091169790122195923520700400385006250000) := rfl
  have hInt10 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25795969020800560052405798169335768214214369 : Int) * 1 * (25012364679160488783694082801601540025000000 : Int) = (25795969020800560052405798169335768214214369 : Int) * 6253091169790122195923520700400385006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P01LogArgument / pow2z q11EdgeS000G020082P01LogK) = N3.frac (25795969020800560052405798169335768214214369) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25012364679160488783694082801601540025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133957874512 : Int) * 25012364679160488783694082801601540025000000 ≤ (25795969020800560052405798169335768214214369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19841904184380752731474881615386177398713344 rfl
  have hInt18 : (25795969020800560052405798169335768214214369 : Int) * 1099511627776 < ((1133957874512 : Int)+1) * 25012364679160488783694082801601540025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5170460494779736052219201186215362626286655 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082P01LogArgument / pow2z q11EdgeS000G020082P01LogK)) = N3.frac (1133957874512) 1099511627776 := root129_rdn_cert (1133957874512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P01LogDown = N3.frac (70872367157) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133957874512 : Int) * 68719476736 = (70872367157 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082P01LogArgument / pow2z q11EdgeS000G020082P01LogK)) = q11EdgeS000G020082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P01LogUp_exact : rup (q11EdgeS000G020082P01LogArgument / pow2z q11EdgeS000G020082P01LogK) = q11EdgeS000G020082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G020082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P01LogArgument = N3.frac (25795969020800560052405798169335768214214369) (6253091169790122195923520700400385006250000) := rfl
  have hInt10 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25795969020800560052405798169335768214214369 : Int) * 1 * (25012364679160488783694082801601540025000000 : Int) = (25795969020800560052405798169335768214214369 : Int) * 6253091169790122195923520700400385006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P01LogArgument / pow2z q11EdgeS000G020082P01LogK) = N3.frac (25795969020800560052405798169335768214214369) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25012364679160488783694082801601540025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133957874513 : Int)-1) * 25012364679160488783694082801601540025000000 < (25795969020800560052405798169335768214214369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19841904184380752731474881615386177398713343 rfl
  have hInt18 : (25795969020800560052405798169335768214214369 : Int) * 1099511627776 ≤ (1133957874513 : Int) * 25012364679160488783694082801601540025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5170460494779736052219201186215362626286656 rfl
  have hBridge19 : (rup (q11EdgeS000G020082P01LogArgument / pow2z q11EdgeS000G020082P01LogK)) = N3.frac (1133957874513) 1099511627776 := root129_rup_cert (1133957874513 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P01LogUp = N3.frac (1133957874513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133957874513 : Int) * 1099511627776 = (1133957874513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082P01LogArgument / pow2z q11EdgeS000G020082P01LogK)) = q11EdgeS000G020082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P01LogY_exact : logCoordinate q11EdgeS000G020082P01LogDown = q11EdgeS000G020082P01LogY := by
  have hBridge1 : q11EdgeS000G020082P01LogDown = N3.frac (70872367157) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((70872367157 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (2152890421 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082P01LogDown - (1 : Rat)) = N3.frac (2152890421) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((70872367157 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (139591843893 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082P01LogDown + (1 : Rat)) = N3.frac (139591843893) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2152890421 : Int) * 68719476736 * (139591843893 : Int) = (2152890421 : Int) * 68719476736 * (139591843893 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082P01LogDown - (1 : Rat)) / (q11EdgeS000G020082P01LogDown + (1 : Rat))) = N3.frac (2152890421) (139591843893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082P01LogDown = ((q11EdgeS000G020082P01LogDown - (1 : Rat)) / (q11EdgeS000G020082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082P01LogDown = N3.frac (2152890421) (139591843893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt23 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2152890421 : Int) * 139591843893 = (2152890421 : Int) * 139591843893 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082P01LogDown = q11EdgeS000G020082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082P01LogH0 : Rat := ((98333822451828880173781529376293665980998863654259317541962667611341384574253432922417934094419433724276650859268 : Rat) / 98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715)
def q11EdgeS000G020082P01LogH1 : Rat := ((1682244544420663853687012785533894562245503866445120614646499728210489166413392650447217633 : Rat) / 5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035)
def q11EdgeS000G020082P01LogH2 : Rat := ((51800278917793630965855599416865677175115913629637415491163120231968 : Rat) / 258957389349421630547641163111441199784397918714859038831752699634715)
def q11EdgeS000G020082P01LogH3 : Rat := ((379769890995745832061527010806524032068002805 : Rat) / 2657897421686470562484508976142784147425381207)
def q11EdgeS000G020082P01LogH4 : Rat := ((2165519455862707044092 : Rat) / 19485882881447681395449)
def q11EdgeS000G020082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P01LogP1 : Rat := ((4634937164833557241 : Rat) / 19485882881447681395449)
def q11EdgeS000G020082P01LogP2 : Rat := ((21482642521955333765959226722023532081 : Rat) / 379699631669495794640644139448969163917911601)
def q11EdgeS000G020082P01LogP3 : Rat := ((99570698223844474649858867981795878869676567622513348521 : Rat) / 7398782552840618015646890374612605708125654820424543966621505703849)
def q11EdgeS000G020082P01LogP4 : Rat := ((461503929726123423006598155266026193469395246949324040415839490722836190561 : Rat) / 144171810289950773810433333743679819774112677548425466379666386750661654260481633250383201)
def q11EdgeS000G020082P01LogP5 : Rat := ((2139041715604343737317339733163202993807992541552460939587604683754106341701137339702977402201 : Rat) / 2809315010116274466940439696908702399927303231406672431282623177137460826237075706371949596764248270037667452249)
def q11EdgeS000G020082P01LogP6 : Rat := ((9914323944783905218765855004145843282711922201317845811237994980035285958747434841466425970358483900828012887441 : Rat) / 54741983264218732518836789641711097375748776183314570264696221917402920802627277530276541830112970134470960953553621190184840893414801)
theorem q11EdgeS000G020082P01LogH6_exact : hsum (q11EdgeS000G020082P01LogY ^ 2) 6 0 = q11EdgeS000G020082P01LogH6 := by
  have hBridge1 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt2 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge6 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge8 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082P01LogH5_exact : hsum (q11EdgeS000G020082P01LogY ^ 2) 5 1 = q11EdgeS000G020082P01LogH5 := by
  have hBridge1 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt2 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge6 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge8 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4634937164833557241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19485882881447681395449 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH6)) = q11EdgeS000G020082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P01LogY ^ 2) 5 0 q11EdgeS000G020082P01LogH6 q11EdgeS000G020082P01LogH5 q11EdgeS000G020082P01LogH6_exact hBridge32
theorem q11EdgeS000G020082P01LogH4_exact : hsum (q11EdgeS000G020082P01LogY ^ 2) 4 2 = q11EdgeS000G020082P01LogH4 := by
  have hBridge1 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt2 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge6 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge8 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P01LogH4 = N3.frac (2165519455862707044092) (19485882881447681395449) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4634937164833557241 : Int) * (1 : Int) * (19485882881447681395449 : Int) = (421357924075777931 : Int) * 19485882881447681395449 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH5) = N3.frac (421357924075777931) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19485882881447681395449 + (421357924075777931 : Int) * 9) * (19485882881447681395449 : Int) = (2165519455862707044092 : Int) * 9 * 19485882881447681395449 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH5)) = N3.frac (2165519455862707044092) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2165519455862707044092 : Int) * 19485882881447681395449 = (2165519455862707044092 : Int) * 19485882881447681395449 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH5)) = q11EdgeS000G020082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P01LogY ^ 2) 4 1 q11EdgeS000G020082P01LogH5 q11EdgeS000G020082P01LogH4 q11EdgeS000G020082P01LogH5_exact hBridge32
theorem q11EdgeS000G020082P01LogH3_exact : hsum (q11EdgeS000G020082P01LogY ^ 2) 3 3 = q11EdgeS000G020082P01LogH3 := by
  have hBridge1 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt2 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge6 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge8 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P01LogH3 = N3.frac (379769890995745832061527010806524032068002805) (2657897421686470562484508976142784147425381207) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P01LogH4 = N3.frac (2165519455862707044092) (19485882881447681395449) := rfl
  have hInt19 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (379699631669495794640644139448969163917911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4634937164833557241 : Int) * (2165519455862707044092 : Int) * (379699631669495794640644139448969163917911601 : Int) = (10037046607148202983267336793552592870172 : Int) * 19485882881447681395449 * 19485882881447681395449 := rfl
  have hBridge23 : ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH4) = N3.frac (10037046607148202983267336793552592870172) (379699631669495794640644139448969163917911601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (379699631669495794640644139448969163917911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2657897421686470562484508976142784147425381207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 379699631669495794640644139448969163917911601 + (10037046607148202983267336793552592870172 : Int) * 7) * (2657897421686470562484508976142784147425381207 : Int) = (379769890995745832061527010806524032068002805 : Int) * 7 * 379699631669495794640644139448969163917911601 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH4)) = N3.frac (379769890995745832061527010806524032068002805) (2657897421686470562484508976142784147425381207) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2657897421686470562484508976142784147425381207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2657897421686470562484508976142784147425381207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (379769890995745832061527010806524032068002805 : Int) * 2657897421686470562484508976142784147425381207 = (379769890995745832061527010806524032068002805 : Int) * 2657897421686470562484508976142784147425381207 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH4)) = q11EdgeS000G020082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P01LogY ^ 2) 3 2 q11EdgeS000G020082P01LogH4 q11EdgeS000G020082P01LogH3 q11EdgeS000G020082P01LogH4_exact hBridge32
theorem q11EdgeS000G020082P01LogH2_exact : hsum (q11EdgeS000G020082P01LogY ^ 2) 2 4 = q11EdgeS000G020082P01LogH2 := by
  have hBridge1 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt2 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge6 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge8 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P01LogH2 = N3.frac (51800278917793630965855599416865677175115913629637415491163120231968) (258957389349421630547641163111441199784397918714859038831752699634715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P01LogH3 = N3.frac (379769890995745832061527010806524032068002805) (2657897421686470562484508976142784147425381207) := rfl
  have hInt19 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2657897421686470562484508976142784147425381207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51791477869884326109528232622288239956879583742971807766350539926943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4634937164833557241 : Int) * (379769890995745832061527010806524032068002805 : Int) * (51791477869884326109528232622288239956879583742971807766350539926943 : Int) = (1760209581860971265473358915487443647265977333121544962516061005 : Int) * 19485882881447681395449 * 2657897421686470562484508976142784147425381207 := rfl
  have hBridge23 : ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH3) = N3.frac (1760209581860971265473358915487443647265977333121544962516061005) (51791477869884326109528232622288239956879583742971807766350539926943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51791477869884326109528232622288239956879583742971807766350539926943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (258957389349421630547641163111441199784397918714859038831752699634715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51791477869884326109528232622288239956879583742971807766350539926943 + (1760209581860971265473358915487443647265977333121544962516061005 : Int) * 5) * (258957389349421630547641163111441199784397918714859038831752699634715 : Int) = (51800278917793630965855599416865677175115913629637415491163120231968 : Int) * 5 * 51791477869884326109528232622288239956879583742971807766350539926943 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH3)) = N3.frac (51800278917793630965855599416865677175115913629637415491163120231968) (258957389349421630547641163111441199784397918714859038831752699634715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258957389349421630547641163111441199784397918714859038831752699634715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258957389349421630547641163111441199784397918714859038831752699634715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51800278917793630965855599416865677175115913629637415491163120231968 : Int) * 258957389349421630547641163111441199784397918714859038831752699634715 = (51800278917793630965855599416865677175115913629637415491163120231968 : Int) * 258957389349421630547641163111441199784397918714859038831752699634715 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH3)) = q11EdgeS000G020082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P01LogY ^ 2) 2 3 q11EdgeS000G020082P01LogH3 q11EdgeS000G020082P01LogH2 q11EdgeS000G020082P01LogH3_exact hBridge32
theorem q11EdgeS000G020082P01LogH1_exact : hsum (q11EdgeS000G020082P01LogY ^ 2) 1 5 = q11EdgeS000G020082P01LogH1 := by
  have hBridge1 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt2 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge6 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge8 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P01LogH1 = N3.frac (1682244544420663853687012785533894562245503866445120614646499728210489166413392650447217633) (5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P01LogH2 = N3.frac (51800278917793630965855599416865677175115913629637415491163120231968) (258957389349421630547641163111441199784397918714859038831752699634715) := rfl
  have hInt19 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (258957389349421630547641163111441199784397918714859038831752699634715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4634937164833557241 : Int) * (51800278917793630965855599416865677175115913629637415491163120231968 : Int) * (5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 : Int) = (240091037904825898623891857629998214189295046823506883725216119436533374440262526080288 : Int) * 19485882881447681395449 * 258957389349421630547641163111441199784397918714859038831752699634715 := rfl
  have hBridge23 : ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH2) = N3.frac (240091037904825898623891857629998214189295046823506883725216119436533374440262526080288) (5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 + (240091037904825898623891857629998214189295046823506883725216119436533374440262526080288 : Int) * 3) * (5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 : Int) = (1682244544420663853687012785533894562245503866445120614646499728210489166413392650447217633 : Int) * 3 * 5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH2)) = N3.frac (1682244544420663853687012785533894562245503866445120614646499728210489166413392650447217633) (5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1682244544420663853687012785533894562245503866445120614646499728210489166413392650447217633 : Int) * 5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 = (1682244544420663853687012785533894562245503866445120614646499728210489166413392650447217633 : Int) * 5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH2)) = q11EdgeS000G020082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P01LogY ^ 2) 1 4 q11EdgeS000G020082P01LogH2 q11EdgeS000G020082P01LogH1 q11EdgeS000G020082P01LogH2_exact hBridge32
theorem q11EdgeS000G020082P01LogH0_exact : hsum (q11EdgeS000G020082P01LogY ^ 2) 0 6 = q11EdgeS000G020082P01LogH0 := by
  have hBridge1 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt2 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge6 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge8 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P01LogH0 = N3.frac (98333822451828880173781529376293665980998863654259317541962667611341384574253432922417934094419433724276650859268) (98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P01LogH1 = N3.frac (1682244544420663853687012785533894562245503866445120614646499728210489166413392650447217633) (5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035) := rfl
  have hInt19 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4634937164833557241 : Int) * (1682244544420663853687012785533894562245503866445120614646499728210489166413392650447217633 : Int) * (98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 : Int) = (7797097759273830866139984489081983543250555025782447070856411530255655955783199399698207670744272958290030553 : Int) * 19485882881447681395449 * 5046013360148277083365166681028793692093943714194891323288323536273157899116857163763412035 := rfl
  have hBridge23 : ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH1) = N3.frac (7797097759273830866139984489081983543250555025782447070856411530255655955783199399698207670744272958290030553) (98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 + (7797097759273830866139984489081983543250555025782447070856411530255655955783199399698207670744272958290030553 : Int) * 1) * (98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 : Int) = (98333822451828880173781529376293665980998863654259317541962667611341384574253432922417934094419433724276650859268 : Int) * 1 * 98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH1)) = N3.frac (98333822451828880173781529376293665980998863654259317541962667611341384574253432922417934094419433724276650859268) (98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98333822451828880173781529376293665980998863654259317541962667611341384574253432922417934094419433724276650859268 : Int) * 98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 = (98333822451828880173781529376293665980998863654259317541962667611341384574253432922417934094419433724276650859268 : Int) * 98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P01LogY ^ 2) * q11EdgeS000G020082P01LogH1)) = q11EdgeS000G020082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P01LogY ^ 2) 0 5 q11EdgeS000G020082P01LogH1 q11EdgeS000G020082P01LogH0 q11EdgeS000G020082P01LogH1_exact hBridge32
theorem q11EdgeS000G020082P01LogP0_exact : (q11EdgeS000G020082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P01LogP0 := by
  have hBridge1 : q11EdgeS000G020082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082P01LogP1_exact : (q11EdgeS000G020082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P01LogP1 := by
  have hBridge1 : q11EdgeS000G020082P01LogP1 = N3.frac (4634937164833557241) (19485882881447681395449) := rfl
  have hBridge2 : q11EdgeS000G020082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt4 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge8 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge10 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4634937164833557241 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 1 * 19485882881447681395449 := rfl
  have hBridge15 : (q11EdgeS000G020082P01LogP0 * (q11EdgeS000G020082P01LogY ^ 2)) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4634937164833557241 : Int) * 19485882881447681395449 = (4634937164833557241 : Int) * 19485882881447681395449 := rfl
  have hBridge19 : (q11EdgeS000G020082P01LogP0 * (q11EdgeS000G020082P01LogY ^ 2)) = q11EdgeS000G020082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P01LogY ^ 2) 0 q11EdgeS000G020082P01LogP0 q11EdgeS000G020082P01LogP1 q11EdgeS000G020082P01LogP0_exact hBridge19
theorem q11EdgeS000G020082P01LogP2_exact : (q11EdgeS000G020082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P01LogP2 := by
  have hBridge1 : q11EdgeS000G020082P01LogP2 = N3.frac (21482642521955333765959226722023532081) (379699631669495794640644139448969163917911601) := rfl
  have hBridge2 : q11EdgeS000G020082P01LogP1 = N3.frac (4634937164833557241) (19485882881447681395449) := rfl
  have hBridge3 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt4 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge8 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge10 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge9.trans hBridge8
  have hInt11 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (379699631669495794640644139448969163917911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4634937164833557241 : Int) * (4634937164833557241 : Int) * (379699631669495794640644139448969163917911601 : Int) = (21482642521955333765959226722023532081 : Int) * 19485882881447681395449 * 19485882881447681395449 := rfl
  have hBridge15 : (q11EdgeS000G020082P01LogP1 * (q11EdgeS000G020082P01LogY ^ 2)) = N3.frac (21482642521955333765959226722023532081) (379699631669495794640644139448969163917911601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (379699631669495794640644139448969163917911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (379699631669495794640644139448969163917911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21482642521955333765959226722023532081 : Int) * 379699631669495794640644139448969163917911601 = (21482642521955333765959226722023532081 : Int) * 379699631669495794640644139448969163917911601 := rfl
  have hBridge19 : (q11EdgeS000G020082P01LogP1 * (q11EdgeS000G020082P01LogY ^ 2)) = q11EdgeS000G020082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P01LogY ^ 2) 1 q11EdgeS000G020082P01LogP1 q11EdgeS000G020082P01LogP2 q11EdgeS000G020082P01LogP1_exact hBridge19
theorem q11EdgeS000G020082P01LogP3_exact : (q11EdgeS000G020082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P01LogP3 := by
  have hBridge1 : q11EdgeS000G020082P01LogP3 = N3.frac (99570698223844474649858867981795878869676567622513348521) (7398782552840618015646890374612605708125654820424543966621505703849) := rfl
  have hBridge2 : q11EdgeS000G020082P01LogP2 = N3.frac (21482642521955333765959226722023532081) (379699631669495794640644139448969163917911601) := rfl
  have hBridge3 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt4 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge8 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge10 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge9.trans hBridge8
  have hInt11 : (379699631669495794640644139448969163917911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7398782552840618015646890374612605708125654820424543966621505703849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21482642521955333765959226722023532081 : Int) * (4634937164833557241 : Int) * (7398782552840618015646890374612605708125654820424543966621505703849 : Int) = (99570698223844474649858867981795878869676567622513348521 : Int) * 379699631669495794640644139448969163917911601 * 19485882881447681395449 := rfl
  have hBridge15 : (q11EdgeS000G020082P01LogP2 * (q11EdgeS000G020082P01LogY ^ 2)) = N3.frac (99570698223844474649858867981795878869676567622513348521) (7398782552840618015646890374612605708125654820424543966621505703849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7398782552840618015646890374612605708125654820424543966621505703849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7398782552840618015646890374612605708125654820424543966621505703849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99570698223844474649858867981795878869676567622513348521 : Int) * 7398782552840618015646890374612605708125654820424543966621505703849 = (99570698223844474649858867981795878869676567622513348521 : Int) * 7398782552840618015646890374612605708125654820424543966621505703849 := rfl
  have hBridge19 : (q11EdgeS000G020082P01LogP2 * (q11EdgeS000G020082P01LogY ^ 2)) = q11EdgeS000G020082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P01LogY ^ 2) 2 q11EdgeS000G020082P01LogP2 q11EdgeS000G020082P01LogP3 q11EdgeS000G020082P01LogP2_exact hBridge19
theorem q11EdgeS000G020082P01LogP4_exact : (q11EdgeS000G020082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P01LogP4 := by
  have hBridge1 : q11EdgeS000G020082P01LogP4 = N3.frac (461503929726123423006598155266026193469395246949324040415839490722836190561) (144171810289950773810433333743679819774112677548425466379666386750661654260481633250383201) := rfl
  have hBridge2 : q11EdgeS000G020082P01LogP3 = N3.frac (99570698223844474649858867981795878869676567622513348521) (7398782552840618015646890374612605708125654820424543966621505703849) := rfl
  have hBridge3 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt4 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge8 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge10 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge9.trans hBridge8
  have hInt11 : (7398782552840618015646890374612605708125654820424543966621505703849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144171810289950773810433333743679819774112677548425466379666386750661654260481633250383201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99570698223844474649858867981795878869676567622513348521 : Int) * (4634937164833557241 : Int) * (144171810289950773810433333743679819774112677548425466379666386750661654260481633250383201 : Int) = (461503929726123423006598155266026193469395246949324040415839490722836190561 : Int) * 7398782552840618015646890374612605708125654820424543966621505703849 * 19485882881447681395449 := rfl
  have hBridge15 : (q11EdgeS000G020082P01LogP3 * (q11EdgeS000G020082P01LogY ^ 2)) = N3.frac (461503929726123423006598155266026193469395246949324040415839490722836190561) (144171810289950773810433333743679819774112677548425466379666386750661654260481633250383201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144171810289950773810433333743679819774112677548425466379666386750661654260481633250383201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144171810289950773810433333743679819774112677548425466379666386750661654260481633250383201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (461503929726123423006598155266026193469395246949324040415839490722836190561 : Int) * 144171810289950773810433333743679819774112677548425466379666386750661654260481633250383201 = (461503929726123423006598155266026193469395246949324040415839490722836190561 : Int) * 144171810289950773810433333743679819774112677548425466379666386750661654260481633250383201 := rfl
  have hBridge19 : (q11EdgeS000G020082P01LogP3 * (q11EdgeS000G020082P01LogY ^ 2)) = q11EdgeS000G020082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P01LogY ^ 2) 3 q11EdgeS000G020082P01LogP3 q11EdgeS000G020082P01LogP4 q11EdgeS000G020082P01LogP3_exact hBridge19
theorem q11EdgeS000G020082P01LogP5_exact : (q11EdgeS000G020082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P01LogP5 := by
  have hBridge1 : q11EdgeS000G020082P01LogP5 = N3.frac (2139041715604343737317339733163202993807992541552460939587604683754106341701137339702977402201) (2809315010116274466940439696908702399927303231406672431282623177137460826237075706371949596764248270037667452249) := rfl
  have hBridge2 : q11EdgeS000G020082P01LogP4 = N3.frac (461503929726123423006598155266026193469395246949324040415839490722836190561) (144171810289950773810433333743679819774112677548425466379666386750661654260481633250383201) := rfl
  have hBridge3 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt4 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge8 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge10 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge9.trans hBridge8
  have hInt11 : (144171810289950773810433333743679819774112677548425466379666386750661654260481633250383201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2809315010116274466940439696908702399927303231406672431282623177137460826237075706371949596764248270037667452249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (461503929726123423006598155266026193469395246949324040415839490722836190561 : Int) * (4634937164833557241 : Int) * (2809315010116274466940439696908702399927303231406672431282623177137460826237075706371949596764248270037667452249 : Int) = (2139041715604343737317339733163202993807992541552460939587604683754106341701137339702977402201 : Int) * 144171810289950773810433333743679819774112677548425466379666386750661654260481633250383201 * 19485882881447681395449 := rfl
  have hBridge15 : (q11EdgeS000G020082P01LogP4 * (q11EdgeS000G020082P01LogY ^ 2)) = N3.frac (2139041715604343737317339733163202993807992541552460939587604683754106341701137339702977402201) (2809315010116274466940439696908702399927303231406672431282623177137460826237075706371949596764248270037667452249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2809315010116274466940439696908702399927303231406672431282623177137460826237075706371949596764248270037667452249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2809315010116274466940439696908702399927303231406672431282623177137460826237075706371949596764248270037667452249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2139041715604343737317339733163202993807992541552460939587604683754106341701137339702977402201 : Int) * 2809315010116274466940439696908702399927303231406672431282623177137460826237075706371949596764248270037667452249 = (2139041715604343737317339733163202993807992541552460939587604683754106341701137339702977402201 : Int) * 2809315010116274466940439696908702399927303231406672431282623177137460826237075706371949596764248270037667452249 := rfl
  have hBridge19 : (q11EdgeS000G020082P01LogP4 * (q11EdgeS000G020082P01LogY ^ 2)) = q11EdgeS000G020082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P01LogY ^ 2) 4 q11EdgeS000G020082P01LogP4 q11EdgeS000G020082P01LogP5 q11EdgeS000G020082P01LogP4_exact hBridge19
theorem q11EdgeS000G020082P01LogP6_exact : (q11EdgeS000G020082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P01LogP6 := by
  have hBridge1 : q11EdgeS000G020082P01LogP6 = N3.frac (9914323944783905218765855004145843282711922201317845811237994980035285958747434841466425970358483900828012887441) (54741983264218732518836789641711097375748776183314570264696221917402920802627277530276541830112970134470960953553621190184840893414801) := rfl
  have hBridge2 : q11EdgeS000G020082P01LogP5 = N3.frac (2139041715604343737317339733163202993807992541552460939587604683754106341701137339702977402201) (2809315010116274466940439696908702399927303231406672431282623177137460826237075706371949596764248270037667452249) := rfl
  have hBridge3 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hInt4 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge8 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge10 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge9.trans hBridge8
  have hInt11 : (2809315010116274466940439696908702399927303231406672431282623177137460826237075706371949596764248270037667452249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54741983264218732518836789641711097375748776183314570264696221917402920802627277530276541830112970134470960953553621190184840893414801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2139041715604343737317339733163202993807992541552460939587604683754106341701137339702977402201 : Int) * (4634937164833557241 : Int) * (54741983264218732518836789641711097375748776183314570264696221917402920802627277530276541830112970134470960953553621190184840893414801 : Int) = (9914323944783905218765855004145843282711922201317845811237994980035285958747434841466425970358483900828012887441 : Int) * 2809315010116274466940439696908702399927303231406672431282623177137460826237075706371949596764248270037667452249 * 19485882881447681395449 := rfl
  have hBridge15 : (q11EdgeS000G020082P01LogP5 * (q11EdgeS000G020082P01LogY ^ 2)) = N3.frac (9914323944783905218765855004145843282711922201317845811237994980035285958747434841466425970358483900828012887441) (54741983264218732518836789641711097375748776183314570264696221917402920802627277530276541830112970134470960953553621190184840893414801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54741983264218732518836789641711097375748776183314570264696221917402920802627277530276541830112970134470960953553621190184840893414801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54741983264218732518836789641711097375748776183314570264696221917402920802627277530276541830112970134470960953553621190184840893414801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9914323944783905218765855004145843282711922201317845811237994980035285958747434841466425970358483900828012887441 : Int) * 54741983264218732518836789641711097375748776183314570264696221917402920802627277530276541830112970134470960953553621190184840893414801 = (9914323944783905218765855004145843282711922201317845811237994980035285958747434841466425970358483900828012887441 : Int) * 54741983264218732518836789641711097375748776183314570264696221917402920802627277530276541830112970134470960953553621190184840893414801 := rfl
  have hBridge19 : (q11EdgeS000G020082P01LogP5 * (q11EdgeS000G020082P01LogY ^ 2)) = q11EdgeS000G020082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P01LogY ^ 2) 5 q11EdgeS000G020082P01LogP5 q11EdgeS000G020082P01LogP6 q11EdgeS000G020082P01LogP5_exact hBridge19
def q11EdgeS000G020082P01LogPositive : QI := ⟨((194770556223 : Rat) / 137438953472), ((779082224893 : Rat) / 549755813888)⟩
theorem q11EdgeS000G020082P01LogPositive_exact : logPos q11EdgeS000G020082P01LogArgument q11EdgeS000G020082P01LogK = q11EdgeS000G020082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082P01LogArgument q11EdgeS000G020082P01LogK q11EdgeS000G020082P01LogDown q11EdgeS000G020082P01LogUp q11EdgeS000G020082P01LogY q11EdgeS000G020082P01LogH0 q11EdgeS000G020082P01LogP6 q11EdgeS000G020082P01LogPositive
    q11EdgeS000G020082P01LogDown_exact q11EdgeS000G020082P01LogUp_exact q11EdgeS000G020082P01LogY_exact q11EdgeS000G020082P01LogH0_exact q11EdgeS000G020082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P01LogDown = N3.frac (70872367157) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G020082P01LogUp = N3.frac (1133957874513) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P01LogY = N3.frac (2152890421) (139591843893) := rfl
  have hBridge7 : q11EdgeS000G020082P01LogH0 = N3.frac (98333822451828880173781529376293665980998863654259317541962667611341384574253432922417934094419433724276650859268) (98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715) := rfl
  have hBridge8 : q11EdgeS000G020082P01LogP6 = N3.frac (9914323944783905218765855004145843282711922201317845811237994980035285958747434841466425970358483900828012887441) (54741983264218732518836789641711097375748776183314570264696221917402920802627277530276541830112970134470960953553621190184840893414801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (70872367157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70872367156 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (139591843893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139591843892 rfl
  have hInt15 : (0 : Int) * 139591843893 ≤ (2152890421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2152890421 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G020082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2152890421 : Int) * (98333822451828880173781529376293665980998863654259317541962667611341384574253432922417934094419433724276650859268 : Int) * (13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495 : Int) = (211701944416857130057291069940952737973466021573139940586088692640063817810787378965039606470484908421239556788879496271828 : Int) * 139591843893 * 98326025354069606342915389391804583997455613099233535094891811199811128918297649723018235886748689451318360828715 := rfl
  have hBridge21 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogH0) = N3.frac (211701944416857130057291069940952737973466021573139940586088692640063817810787378965039606470484908421239556788879496271828) (13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (211701944416857130057291069940952737973466021573139940586088692640063817810787378965039606470484908421239556788879496271828 : Int) * (13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495 : Int) = (423403888833714260114582139881905475946932043146279881172177385280127635621574757930079212940969816842479113577758992543656 : Int) * 1 * 13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogH0)) = N3.frac (423403888833714260114582139881905475946932043146279881172177385280127635621574757930079212940969816842479113577758992543656) (13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (54741983264218732518836789641711097375748776183314570264696221917402920802627277530276541830112970134470960953553621190184840893414801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7641534382212039882375787821611014906281245128967043843701854698960993660662589189269949608269014253565641599570155512785139173808601552887660293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2152890421 : Int) * (9914323944783905218765855004145843282711922201317845811237994980035285958747434841466425970358483900828012887441 : Int) * (7641534382212039882375787821611014906281245128967043843701854698960993660662589189269949608269014253565641599570155512785139173808601552887660293 : Int) = (21344453051416202460452918680300501290317692209714423823369253543764053382583153628514722064690409926175342913836280102661 : Int) * 139591843893 * 54741983264218732518836789641711097375748776183314570264696221917402920802627277530276541830112970134470960953553621190184840893414801 := rfl
  have hBridge31 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogP6) = N3.frac (21344453051416202460452918680300501290317692209714423823369253543764053382583153628514722064690409926175342913836280102661) (7641534382212039882375787821611014906281245128967043843701854698960993660662589189269949608269014253565641599570155512785139173808601552887660293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (139591843893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2152890421 : Int) * (2152890421 : Int) * (19485882881447681395449 : Int) = (4634937164833557241 : Int) * 139591843893 * 139591843893 := rfl
  have hBridge36 : (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) = N3.frac (4634937164833557241) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G020082P01LogY ^ 2) = (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogY) := pow_two q11EdgeS000G020082P01LogY
  have hBridge38 : (q11EdgeS000G020082P01LogY ^ 2) = N3.frac (4634937164833557241) (19485882881447681395449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 19485882881447681395449 - (4634937164833557241 : Int) * 1) * (19485882881447681395449 : Int) = (19481247944282847838208 : Int) * 1 * 19485882881447681395449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G020082P01LogY ^ 2)) = N3.frac (19481247944282847838208) (19485882881447681395449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7641534382212039882375787821611014906281245128967043843701854698960993660662589189269949608269014253565641599570155512785139173808601552887660293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (19485882881447681395449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7639716757015380757310030765710988680064304193928461974135497512052849357062686314778196293880869381524971996402955636058683612934701858219360256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19481247944282847838208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21344453051416202460452918680300501290317692209714423823369253543764053382583153628514722064690409926175342913836280102661 : Int) * 19485882881447681395449 * (7639716757015380757310030765710988680064304193928461974135497512052849357062686314778196293880869381524971996402955636058683612934701858219360256 : Int) = (21344453051416202460452918680300501290317692209714423823369253543764053382583153628514722064690409926175342913836280102661 : Int) * 7641534382212039882375787821611014906281245128967043843701854698960993660662589189269949608269014253565641599570155512785139173808601552887660293 * (19481247944282847838208 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogP6) / ((1 : Rat) - (q11EdgeS000G020082P01LogY ^ 2))) = N3.frac (21344453051416202460452918680300501290317692209714423823369253543764053382583153628514722064690409926175342913836280102661) (7639716757015380757310030765710988680064304193928461974135497512052849357062686314778196293880869381524971996402955636058683612934701858219360256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7639716757015380757310030765710988680064304193928461974135497512052849357062686314778196293880869381524971996402955636058683612934701858219360256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3819858378507690378655015382855494340032152096964230987067748756026424678531343157389098146940434690762485998201477818029341806467350929109680128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21344453051416202460452918680300501290317692209714423823369253543764053382583153628514722064690409926175342913836280102661 : Int) * (3819858378507690378655015382855494340032152096964230987067748756026424678531343157389098146940434690762485998201477818029341806467350929109680128 : Int) = (21344453051416202460452918680300501290317692209714423823369253543764053382583153628514722064690409926175342913836280102661 : Int) * 1 * 7639716757015380757310030765710988680064304193928461974135497512052849357062686314778196293880869381524971996402955636058683612934701858219360256 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogP6) / ((1 : Rat) - (q11EdgeS000G020082P01LogY ^ 2)))) = N3.frac (21344453051416202460452918680300501290317692209714423823369253543764053382583153628514722064690409926175342913836280102661) (3819858378507690378655015382855494340032152096964230987067748756026424678531343157389098146940434690762485998201477818029341806467350929109680128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G020082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G020082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G020082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G020082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133957874513 : Int) * 68719476736 - (70872367157 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS000G020082P01LogUp - q11EdgeS000G020082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133957874512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (70872367157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1133957874512 : Int) = (1 : Int) * 1099511627776 * (70872367157 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G020082P01LogUp - q11EdgeS000G020082P01LogDown) / q11EdgeS000G020082P01LogDown) = N3.frac (1) (1133957874512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3819858378507690378655015382855494340032152096964230987067748756026424678531343157389098146940434690762485998201477818029341806467350929109680128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (44565014415923054417641846133314100633708441131249361515790402153641621249532336836206145047638404725562336645683907877008987742119094172946268160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((423403888833714260114582139881905475946932043146279881172177385280127635621574757930079212940969816842479113577758992543656 : Int) * 3819858378507690378655015382855494340032152096964230987067748756026424678531343157389098146940434690762485998201477818029341806467350929109680128 - (21344453051416202460452918680300501290317692209714423823369253543764053382583153628514722064690409926175342913836280102661 : Int) * 13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495) * (44565014415923054417641846133314100633708441131249361515790402153641621249532336836206145047638404725562336645683907877008987742119094172946268160 : Int) = (1374739356490526560397444472356747346427353873105158376896255434273995975050923098242911772295301571195526363885667409110439789631583425176270363 : Int) * 13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495 * 3819858378507690378655015382855494340032152096964230987067748756026424678531343157389098146940434690762485998201477818029341806467350929109680128 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogP6) / ((1 : Rat) - (q11EdgeS000G020082P01LogY ^ 2))))) = N3.frac (1374739356490526560397444472356747346427353873105158376896255434273995975050923098242911772295301571195526363885667409110439789631583425176270363) (44565014415923054417641846133314100633708441131249361515790402153641621249532336836206145047638404725562336645683907877008987742119094172946268160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G020082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (44565014415923054417641846133314100633708441131249361515790402153641621249532336836206145047638404725562336645683907877008987742119094172946268160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4250050965874009553684410680133256972666591752171455527857818808902895092919572528477301125301208946758493103569403445912264608585271279616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1374739356490526560397444472356747346427353873105158376896255434273995975050923098242911772295301571195526363885667409110439789631583425176270363 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 44565014415923054417641846133314100633708441131249361515790402153641621249532336836206145047638404725562336645683907877008987742119094172946268160) * (4250050965874009553684410680133256972666591752171455527857818808902895092919572528477301125301208946758493103569403445912264608585271279616000000000000000000000 : Int) = (6022927050067071215261613916593387385999787322972303933967766510532868071080512605637888668229235347350433250674547421125942282998987252134534766781224944184619 : Int) * 44565014415923054417641846133314100633708441131249361515790402153641621249532336836206145047638404725562336645683907877008987742119094172946268160 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogP6) / ((1 : Rat) - (q11EdgeS000G020082P01LogY ^ 2))))) + ((q11EdgeS000G020082P01LogK : Rat) * L2.lo)) = N3.frac (6022927050067071215261613916593387385999787322972303933967766510532868071080512605637888668229235347350433250674547421125942282998987252134534766781224944184619) (4250050965874009553684410680133256972666591752171455527857818808902895092919572528477301125301208946758493103569403445912264608585271279616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3819858378507690378655015382855494340032152096964230987067748756026424678531343157389098146940434690762485998201477818029341806467350929109680128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (133695043247769163252925538399942301901125323393748084547371206460924863748597010508618435142915214176687009937051723631026963226357282518838804480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((423403888833714260114582139881905475946932043146279881172177385280127635621574757930079212940969816842479113577758992543656 : Int) * 3819858378507690378655015382855494340032152096964230987067748756026424678531343157389098146940434690762485998201477818029341806467350929109680128 + (21344453051416202460452918680300501290317692209714423823369253543764053382583153628514722064690409926175342913836280102661 : Int) * 13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495) * (133695043247769163252925538399942301901125323393748084547371206460924863748597010508618435142915214176687009937051723631026963226357282518838804480 : Int) = (4124218069471579681193827528783841173454293323623096165779088541276667934820405142476798800622685534340575122201530556026151642898718815135997359 : Int) * 13725511181844444540876207662488093702934629852944813548916674650728064139047103471444356272695273485210768447846630391787495 * 3819858378507690378655015382855494340032152096964230987067748756026424678531343157389098146940434690762485998201477818029341806467350929109680128 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogP6) / ((1 : Rat) - (q11EdgeS000G020082P01LogY ^ 2))))) = N3.frac (4124218069471579681193827528783841173454293323623096165779088541276667934820405142476798800622685534340575122201530556026151642898718815135997359) (133695043247769163252925538399942301901125323393748084547371206460924863748597010508618435142915214176687009937051723631026963226357282518838804480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (133695043247769163252925538399942301901125323393748084547371206460924863748597010508618435142915214176687009937051723631026963226357282518838804480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133957874512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (133695043247769163252925538399942301901125323393748084547371206460924863748597010508618435142915214176687009937051723631026963226357282518838804480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4124218069471579681193827528783841173454293323623096165779088541276667934820405142476798800622685534340575122201530556026151642898718815135997359 : Int) * 1133957874512 + (1 : Int) * 133695043247769163252925538399942301901125323393748084547371206460924863748597010508618435142915214176687009937051723631026963226357282518838804480) * (133695043247769163252925538399942301901125323393748084547371206460924863748597010508618435142915214176687009937051723631026963226357282518838804480 : Int) = (4124218069589480924487635925308539267644075260510071714667615068247497562528303658609994212649448694490572436987042936327211561211772731149524399 : Int) * 133695043247769163252925538399942301901125323393748084547371206460924863748597010508618435142915214176687009937051723631026963226357282518838804480 * 1133957874512 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogP6) / ((1 : Rat) - (q11EdgeS000G020082P01LogY ^ 2))))) + ((q11EdgeS000G020082P01LogUp - q11EdgeS000G020082P01LogDown) / q11EdgeS000G020082P01LogDown)) = N3.frac (4124218069589480924487635925308539267644075260510071714667615068247497562528303658609994212649448694490572436987042936327211561211772731149524399) (133695043247769163252925538399942301901125323393748084547371206460924863748597010508618435142915214176687009937051723631026963226357282518838804480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G020082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (133695043247769163252925538399942301901125323393748084547371206460924863748597010508618435142915214176687009937051723631026963226357282518838804480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12750152897622028661053232040399770917999775256514366583573456426708685278758717585431903375903626840275479310708210337736793825755813838848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4124218069589480924487635925308539267644075260510071714667615068247497562528303658609994212649448694490572436987042936327211561211772731149524399 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 133695043247769163252925538399942301901125323393748084547371206460924863748597010508618435142915214176687009937051723631026963226357282518838804480) * (12750152897622028661053232040399770917999775256514366583573456426708685278758717585431903375903626840275479310708210337736793825755813838848000000000000000000000 : Int) = (18068781150212457584570651514140002127144933173864810779925026083819235412741648135746359927041520930235010824527292083452791964753103981944029337389412534450303 : Int) * 133695043247769163252925538399942301901125323393748084547371206460924863748597010508618435142915214176687009937051723631026963226357282518838804480 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogP6) / ((1 : Rat) - (q11EdgeS000G020082P01LogY ^ 2))))) + ((q11EdgeS000G020082P01LogUp - q11EdgeS000G020082P01LogDown) / q11EdgeS000G020082P01LogDown)) + ((q11EdgeS000G020082P01LogK : Rat) * L2.hi)) = N3.frac (18068781150212457584570651514140002127144933173864810779925026083819235412741648135746359927041520930235010824527292083452791964753103981944029337389412534450303) (12750152897622028661053232040399770917999775256514366583573456426708685278758717585431903375903626840275479310708210337736793825755813838848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4250050965874009553684410680133256972666591752171455527857818808902895092919572528477301125301208946758493103569403445912264608585271279616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558164449784 : Int) * 4250050965874009553684410680133256972666591752171455527857818808902895092919572528477301125301208946758493103569403445912264608585271279616000000000000000000000 ≤ (6022927050067071215261613916593387385999787322972303933967766510532868071080512605637888668229235347350433250674547421125942282998987252134534766781224944184619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313464986582433734320490883450327870298847206903845754547448839892403178086545186349092481106075095828638257290382508356778504673397165145170455645181752377344 rfl
  have hInt114 : (6022927050067071215261613916593387385999787322972303933967766510532868071080512605637888668229235347350433250674547421125942282998987252134534766781224944184619 : Int) * 1099511627776 < ((1558164449784 : Int)+1) * 4250050965874009553684410680133256972666591752171455527857818808902895092919572528477301125301208946758493103569403445912264608585271279616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3936585979291575819363919796682929102367744545267609773310369969010491914833027342128208644195133850929854846279020937555486103911874114470829544354818247622655 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogP6) / ((1 : Rat) - (q11EdgeS000G020082P01LogY ^ 2))))) + ((q11EdgeS000G020082P01LogK : Rat) * L2.lo))) = N3.frac (1558164449784) 1099511627776 := root129_rdn_cert (1558164449784 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12750152897622028661053232040399770917999775256514366583573456426708685278758717585431903375903626840275479310708210337736793825755813838848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558164449786 : Int)-1) * 12750152897622028661053232040399770917999775256514366583573456426708685278758717585431903375903626840275479310708210337736793825755813838848000000000000000000000 < (18068781150212457584570651514140002127144933173864810779925026083819235412741648135746359927041520930235010824527292083452791964753103981944029337389412534450303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553083499124667563470875688063824146474876960072580406135367745506218406810560748040535177670187904173204832877353958785745162384431429651674141830328906416127 rfl
  have hInt118 : (18068781150212457584570651514140002127144933173864810779925026083819235412741648135746359927041520930235010824527292083452791964753103981944029337389412534450303 : Int) * 1099511627776 ≤ (1558164449786 : Int) * 12750152897622028661053232040399770917999775256514366583573456426708685278758717585431903375903626840275479310708210337736793825755813838848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12197069398497361097582356352335946771524898296441786177438088681202466871948156837391368198233438936102274477830856378951048663371382409196325858169671093583872 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogP6) / ((1 : Rat) - (q11EdgeS000G020082P01LogY ^ 2))))) + ((q11EdgeS000G020082P01LogUp - q11EdgeS000G020082P01LogDown) / q11EdgeS000G020082P01LogDown)) + ((q11EdgeS000G020082P01LogK : Rat) * L2.hi))) = N3.frac (1558164449786) 1099511627776 := root129_rup_cert (1558164449786 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G020082P01LogPositive.lo = N3.frac (194770556223) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G020082P01LogPositive.hi = N3.frac (779082224893) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558164449784 : Int) * 137438953472 = (194770556223 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogP6) / ((1 : Rat) - (q11EdgeS000G020082P01LogY ^ 2))))) + ((q11EdgeS000G020082P01LogK : Rat) * L2.lo))) = q11EdgeS000G020082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558164449786 : Int) * 549755813888 = (779082224893 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P01LogY * q11EdgeS000G020082P01LogP6) / ((1 : Rat) - (q11EdgeS000G020082P01LogY ^ 2))))) + ((q11EdgeS000G020082P01LogUp - q11EdgeS000G020082P01LogDown) / q11EdgeS000G020082P01LogDown)) + ((q11EdgeS000G020082P01LogK : Rat) * L2.hi))) = q11EdgeS000G020082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G020082P01LogValue : QI := ⟨((194770556223 : Rat) / 137438953472), ((779082224893 : Rat) / 549755813888)⟩
theorem q11EdgeS000G020082P01LogValue_exact : logI q11EdgeS000G020082P01LogArgument = q11EdgeS000G020082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082P01LogArgument q11EdgeS000G020082P01LogK q11EdgeS000G020082P01LogPositive q11EdgeS000G020082P01LogValue q11EdgeS000G020082P01LogK_exact q11EdgeS000G020082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P01LogArgument = N3.frac (25795969020800560052405798169335768214214369) (6253091169790122195923520700400385006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6253091169790122195923520700400385006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6253091169790122195923520700400385006249999 rfl
  have hInt7 : (0 : Int) * 6253091169790122195923520700400385006250000 < (25795969020800560052405798169335768214214369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25795969020800560052405798169335768214214368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P01LogPositive.lo = N3.frac (194770556223) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G020082P01LogPositive.hi = N3.frac (779082224893) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G020082P01LogValue.lo = N3.frac (194770556223) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G020082P01LogValue.hi = N3.frac (779082224893) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (194770556223 : Int) * 137438953472 = (194770556223 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G020082P01LogPositive.lo = q11EdgeS000G020082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779082224893 : Int) * 549755813888 = (779082224893 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G020082P01LogPositive.hi = q11EdgeS000G020082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082P01AtanMagnitude : Rat := ((5078175343662997718287 : Rat) / 90023329275000000000)
def q11EdgeS000G020082P01AtanReduced : Rat := ((90023329275000000000 : Rat) / 5078175343662997718287)
def q11EdgeS000G020082P01AtanRatio : Rat := ((90023329275000000000 : Rat) / 5078175343662997718287)
def q11EdgeS000G020082P01AtanDown : Rat := ((4872896789 : Rat) / 274877906944)
def q11EdgeS000G020082P01AtanUp : Rat := ((19491587157 : Rat) / 1099511627776)
def q11EdgeS000G020082P01AtanIndex : Nat := 0
theorem q11EdgeS000G020082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082P01AtanArgument = q11EdgeS000G020082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082P01AtanArgument = N3.frac (5078175343662997718287) (90023329275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (90023329275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90023329274999999999 rfl
  have hInt5 : (0 : Int) * 90023329275000000000 ≤ (5078175343662997718287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078175343662997718287 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082P01AtanMagnitude = N3.frac (5078175343662997718287) (90023329275000000000) := rfl
  have hInt8 : (90023329275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90023329275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078175343662997718287 : Int) * 90023329275000000000 = (5078175343662997718287 : Int) * 90023329275000000000 := rfl
  have hBridge11 : q11EdgeS000G020082P01AtanArgument = q11EdgeS000G020082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082P01AtanMagnitude = q11EdgeS000G020082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G020082P01AtanMagnitude = N3.frac (5078175343662997718287) (90023329275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (90023329275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90023329274999999999 rfl
  have hInt5 : (1 : Int) * 90023329275000000000 < (5078175343662997718287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4988152014387997718286 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (90023329275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5078175343662997718287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078175343662997718287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 90023329275000000000 * (5078175343662997718287 : Int) = (90023329275000000000 : Int) * 1 * (5078175343662997718287 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082P01AtanMagnitude) = N3.frac (90023329275000000000) (5078175343662997718287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082P01AtanReduced = N3.frac (90023329275000000000) (5078175343662997718287) := rfl
  have hInt14 : (5078175343662997718287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5078175343662997718287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (90023329275000000000 : Int) * 5078175343662997718287 = (90023329275000000000 : Int) * 5078175343662997718287 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082P01AtanMagnitude) = q11EdgeS000G020082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082P01AtanIndex_exact : atIdx q11EdgeS000G020082P01AtanReduced = q11EdgeS000G020082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G020082P01AtanReduced = N3.frac (90023329275000000000) (5078175343662997718287) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5078175343662997718287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5078175343662997718286 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (90023329275000000000 : Int) * 8 < (1 : Int) * 5078175343662997718287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4357988709462997718286 rfl
  have hBridge13 : q11EdgeS000G020082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082P01AtanIndex]
theorem q11EdgeS000G020082P01AtanRatio_exact : (q11EdgeS000G020082P01AtanReduced - (q11EdgeS000G020082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082P01AtanReduced * ((q11EdgeS000G020082P01AtanIndex : Rat) / 4)) = q11EdgeS000G020082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G020082P01AtanReduced = N3.frac (90023329275000000000) (5078175343662997718287) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5078175343662997718287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5078175343662997718287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((90023329275000000000 : Int) * 1 - (0 : Int) * 5078175343662997718287) * (5078175343662997718287 : Int) = (90023329275000000000 : Int) * 5078175343662997718287 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082P01AtanReduced - ((q11EdgeS000G020082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (90023329275000000000) (5078175343662997718287) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5078175343662997718287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90023329275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5078175343662997718287 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082P01AtanReduced * ((q11EdgeS000G020082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082P01AtanReduced * ((q11EdgeS000G020082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5078175343662997718287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5078175343662997718287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (90023329275000000000 : Int) * 1 * (5078175343662997718287 : Int) = (90023329275000000000 : Int) * 5078175343662997718287 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P01AtanReduced - ((q11EdgeS000G020082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P01AtanReduced * ((q11EdgeS000G020082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (90023329275000000000) (5078175343662997718287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082P01AtanRatio = N3.frac (90023329275000000000) (5078175343662997718287) := rfl
  have hInt35 : (5078175343662997718287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5078175343662997718287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (90023329275000000000 : Int) * 5078175343662997718287 = (90023329275000000000 : Int) * 5078175343662997718287 := rfl
  have hBridge38 : ((q11EdgeS000G020082P01AtanReduced - ((q11EdgeS000G020082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P01AtanReduced * ((q11EdgeS000G020082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082P01AtanDown_exact : rdn q11EdgeS000G020082P01AtanRatio = q11EdgeS000G020082P01AtanDown := by
  have hBridge1 : q11EdgeS000G020082P01AtanRatio = N3.frac (90023329275000000000) (5078175343662997718287) := rfl
  have hInt2 : 0 < (5078175343662997718287 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19491587156 : Int) * 5078175343662997718287 ≤ (90023329275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4512511624179804478228 rfl
  have hInt4 : (90023329275000000000 : Int) * 1099511627776 < ((19491587156 : Int)+1) * 5078175343662997718287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565663719483193240058 rfl
  have hBridge5 : (rdn q11EdgeS000G020082P01AtanRatio) = N3.frac (19491587156) 1099511627776 := root129_rdn_cert (19491587156 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19491587156 : Int) * 274877906944 = (4872896789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082P01AtanRatio) = q11EdgeS000G020082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082P01AtanUp_exact : rup q11EdgeS000G020082P01AtanRatio = q11EdgeS000G020082P01AtanUp := by
  have hBridge1 : q11EdgeS000G020082P01AtanRatio = N3.frac (90023329275000000000) (5078175343662997718287) := rfl
  have hInt2 : 0 < (5078175343662997718287 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19491587157 : Int)-1) * 5078175343662997718287 < (90023329275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4512511624179804478227 rfl
  have hInt4 : (90023329275000000000 : Int) * 1099511627776 ≤ (19491587157 : Int) * 5078175343662997718287 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 565663719483193240059 rfl
  have hBridge5 : (rup q11EdgeS000G020082P01AtanRatio) = N3.frac (19491587157) 1099511627776 := root129_rup_cert (19491587157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P01AtanUp = N3.frac (19491587157) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19491587157 : Int) * 1099511627776 = (19491587157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082P01AtanRatio) = q11EdgeS000G020082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082P01AtanH0 : Rat := ((8532103263913352269808369774255767078815915515069879099691237534907029591363355947329759983598276002863803949096740413 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G020082P01AtanH1 : Rat := ((37637328261130781471208947114506128998773827110487043887542223859070509335476953305093507172187 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G020082P01AtanH2 : Rat := ((298864802501945878466503147406331480626951401125343106733064987781997133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G020082P01AtanH3 : Rat := ((565051973763108960942342304084231685864092024975 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G020082P01AtanH4 : Rat := ((830922794877011339015807 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G020082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P01AtanP1 : Rat := ((23745123116246510521 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G020082P01AtanP2 : Rat := ((563830871805704394797129374308963691441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G020082P01AtanP3 : Rat := ((13388233467767054327524815237479820327005687104703204150761 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G020082P01AtanP4 : Rat := ((317905252001180663023146218628024558074929309169147727497645538496849456656481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G020082P01AtanP5 : Rat := ((7548699348069407210142563056849256948773862638230086039264668595167218554394030980733752049336601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G020082P01AtanP6 : Rat := ((179244795387437844927138193612212313005173136536551076527744898928598327093652817541005705844465715049935499216879121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G020082P01AtanH6_exact : hsum (-q11EdgeS000G020082P01AtanDown ^ 2) 6 0 = q11EdgeS000G020082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge8 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (-23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082P01AtanH5_exact : hsum (-q11EdgeS000G020082P01AtanDown ^ 2) 5 1 = q11EdgeS000G020082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge8 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (-23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-23745123116246510521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH6)) = q11EdgeS000G020082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P01AtanDown ^ 2) 5 0 q11EdgeS000G020082P01AtanH6 q11EdgeS000G020082P01AtanH5 q11EdgeS000G020082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bdddcad9f9ddc855 : q11EdgeS000G020082P01AtanH4 = N3.frac (830922794877011339015807) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanH4_exact : hsum (-q11EdgeS000G020082P01AtanDown ^ 2) 4 2 = q11EdgeS000G020082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge8 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (-23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P01AtanH4 = N3.frac (830922794877011339015807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bdddcad9f9ddc855
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23745123116246510521 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-23745123116246510521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH5) = N3.frac (-23745123116246510521) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-23745123116246510521 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830922794877011339015807 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH5)) = N3.frac (830922794877011339015807) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830922794877011339015807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830922794877011339015807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH5)) = q11EdgeS000G020082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P01AtanDown ^ 2) 4 1 q11EdgeS000G020082P01AtanH5 q11EdgeS000G020082P01AtanH4 q11EdgeS000G020082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0e50576e20a32bf4 : q11EdgeS000G020082P01AtanH3 = N3.frac (565051973763108960942342304084231685864092024975) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanH3_exact : hsum (-q11EdgeS000G020082P01AtanDown ^ 2) 3 3 = q11EdgeS000G020082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge8 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (-23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P01AtanH3 = N3.frac (565051973763108960942342304084231685864092024975) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0e50576e20a32bf4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P01AtanH4 = N3.frac (830922794877011339015807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bdddcad9f9ddc855
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-23745123116246510521 : Int) * (830922794877011339015807 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-19730364064450279534134259681198306210805447 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH4) = N3.frac (-19730364064450279534134259681198306210805447) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-19730364064450279534134259681198306210805447 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565051973763108960942342304084231685864092024975 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH4)) = N3.frac (565051973763108960942342304084231685864092024975) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565051973763108960942342304084231685864092024975 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565051973763108960942342304084231685864092024975 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH4)) = q11EdgeS000G020082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P01AtanDown ^ 2) 3 2 q11EdgeS000G020082P01AtanH4 q11EdgeS000G020082P01AtanH3 q11EdgeS000G020082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0577e813deafca42 : q11EdgeS000G020082P01AtanH2 = N3.frac (298864802501945878466503147406331480626951401125343106733064987781997133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanH2_exact : hsum (-q11EdgeS000G020082P01AtanDown ^ 2) 2 4 = q11EdgeS000G020082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge8 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (-23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P01AtanH2 = N3.frac (298864802501945878466503147406331480626951401125343106733064987781997133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0577e813deafca42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P01AtanH3 = N3.frac (565051973763108960942342304084231685864092024975) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0e50576e20a32bf4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23745123116246510521 : Int) * (565051973763108960942342304084231685864092024975 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-13417228684083115352943175708436856467451246357352187482368532261975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH3) = N3.frac (-13417228684083115352943175708436856467451246357352187482368532261975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-13417228684083115352943175708436856467451246357352187482368532261975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298864802501945878466503147406331480626951401125343106733064987781997133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH3)) = N3.frac (298864802501945878466503147406331480626951401125343106733064987781997133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298864802501945878466503147406331480626951401125343106733064987781997133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298864802501945878466503147406331480626951401125343106733064987781997133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH3)) = q11EdgeS000G020082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P01AtanDown ^ 2) 2 3 q11EdgeS000G020082P01AtanH3 q11EdgeS000G020082P01AtanH2 q11EdgeS000G020082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc443bd9bb6b44e2 : q11EdgeS000G020082P01AtanH1 = N3.frac (37637328261130781471208947114506128998773827110487043887542223859070509335476953305093507172187) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanH1_exact : hsum (-q11EdgeS000G020082P01AtanDown ^ 2) 1 5 = q11EdgeS000G020082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge8 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (-23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P01AtanH1 = N3.frac (37637328261130781471208947114506128998773827110487043887542223859070509335476953305093507172187) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fc443bd9bb6b44e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P01AtanH2 = N3.frac (298864802501945878466503147406331480626951401125343106733064987781997133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0577e813deafca42
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23745123116246510521 : Int) * (298864802501945878466503147406331480626951401125343106733064987781997133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-7096581530521403031929207299179417457308804459458024213651644998457084149509025175676336293 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH2) = N3.frac (-7096581530521403031929207299179417457308804459458024213651644998457084149509025175676336293) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-7096581530521403031929207299179417457308804459458024213651644998457084149509025175676336293 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37637328261130781471208947114506128998773827110487043887542223859070509335476953305093507172187 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH2)) = N3.frac (37637328261130781471208947114506128998773827110487043887542223859070509335476953305093507172187) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37637328261130781471208947114506128998773827110487043887542223859070509335476953305093507172187 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37637328261130781471208947114506128998773827110487043887542223859070509335476953305093507172187 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH2)) = q11EdgeS000G020082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P01AtanDown ^ 2) 1 4 q11EdgeS000G020082P01AtanH2 q11EdgeS000G020082P01AtanH1 q11EdgeS000G020082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_99695d90f0bcb737 : q11EdgeS000G020082P01AtanH0 = N3.frac (8532103263913352269808369774255767078815915515069879099691237534907029591363355947329759983598276002863803949096740413) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanH0_exact : hsum (-q11EdgeS000G020082P01AtanDown ^ 2) 0 6 = q11EdgeS000G020082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge8 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (-23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P01AtanH0 = N3.frac (8532103263913352269808369774255767078815915515069879099691237534907029591363355947329759983598276002863803949096740413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_99695d90f0bcb737
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P01AtanH1 = N3.frac (37637328261130781471208947114506128998773827110487043887542223859070509335476953305093507172187) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fc443bd9bb6b44e2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23745123116246510521 : Int) * (37637328261130781471208947114506128998773827110487043887542223859070509335476953305093507172187 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-893702993327134600809847431584285846665520690294194336314755449934529776508725704642052225238540598381425054079427 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH1) = N3.frac (-893702993327134600809847431584285846665520690294194336314755449934529776508725704642052225238540598381425054079427) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-893702993327134600809847431584285846665520690294194336314755449934529776508725704642052225238540598381425054079427 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532103263913352269808369774255767078815915515069879099691237534907029591363355947329759983598276002863803949096740413 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH1)) = N3.frac (8532103263913352269808369774255767078815915515069879099691237534907029591363355947329759983598276002863803949096740413) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532103263913352269808369774255767078815915515069879099691237534907029591363355947329759983598276002863803949096740413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532103263913352269808369774255767078815915515069879099691237534907029591363355947329759983598276002863803949096740413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P01AtanDown ^ 2)) * q11EdgeS000G020082P01AtanH1)) = q11EdgeS000G020082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P01AtanDown ^ 2) 0 5 q11EdgeS000G020082P01AtanH1 q11EdgeS000G020082P01AtanH0 q11EdgeS000G020082P01AtanH1_exact hBridge33
theorem q11EdgeS000G020082P01AtanP0_exact : (q11EdgeS000G020082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G020082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_80c060054026773a : q11EdgeS000G020082P01AtanP1 = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanP1_exact : (q11EdgeS000G020082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G020082P01AtanP1 = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_80c060054026773a
  have hBridge2 : q11EdgeS000G020082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge10 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23745123116246510521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P01AtanP0 * (q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23745123116246510521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (23745123116246510521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P01AtanP0 * (q11EdgeS000G020082P01AtanDown ^ 2)) = q11EdgeS000G020082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P01AtanDown ^ 2) 0 q11EdgeS000G020082P01AtanP0 q11EdgeS000G020082P01AtanP1 q11EdgeS000G020082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_95f942390900a813 : q11EdgeS000G020082P01AtanP2 = N3.frac (563830871805704394797129374308963691441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanP2_exact : (q11EdgeS000G020082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G020082P01AtanP2 = N3.frac (563830871805704394797129374308963691441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_95f942390900a813
  have hBridge2 : q11EdgeS000G020082P01AtanP1 = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_80c060054026773a
  have hBridge3 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge10 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23745123116246510521 : Int) * (23745123116246510521 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (563830871805704394797129374308963691441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P01AtanP1 * (q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (563830871805704394797129374308963691441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (563830871805704394797129374308963691441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (563830871805704394797129374308963691441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P01AtanP1 * (q11EdgeS000G020082P01AtanDown ^ 2)) = q11EdgeS000G020082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P01AtanDown ^ 2) 1 q11EdgeS000G020082P01AtanP1 q11EdgeS000G020082P01AtanP2 q11EdgeS000G020082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ce39737efb14f99c : q11EdgeS000G020082P01AtanP3 = N3.frac (13388233467767054327524815237479820327005687104703204150761) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanP3_exact : (q11EdgeS000G020082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G020082P01AtanP3 = N3.frac (13388233467767054327524815237479820327005687104703204150761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ce39737efb14f99c
  have hBridge2 : q11EdgeS000G020082P01AtanP2 = N3.frac (563830871805704394797129374308963691441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_95f942390900a813
  have hBridge3 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge10 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (563830871805704394797129374308963691441 : Int) * (23745123116246510521 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (13388233467767054327524815237479820327005687104703204150761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P01AtanP2 * (q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (13388233467767054327524815237479820327005687104703204150761) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13388233467767054327524815237479820327005687104703204150761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (13388233467767054327524815237479820327005687104703204150761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P01AtanP2 * (q11EdgeS000G020082P01AtanDown ^ 2)) = q11EdgeS000G020082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P01AtanDown ^ 2) 2 q11EdgeS000G020082P01AtanP2 q11EdgeS000G020082P01AtanP3 q11EdgeS000G020082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9aaa62c5efb5e27e : q11EdgeS000G020082P01AtanP4 = N3.frac (317905252001180663023146218628024558074929309169147727497645538496849456656481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanP4_exact : (q11EdgeS000G020082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G020082P01AtanP4 = N3.frac (317905252001180663023146218628024558074929309169147727497645538496849456656481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9aaa62c5efb5e27e
  have hBridge2 : q11EdgeS000G020082P01AtanP3 = N3.frac (13388233467767054327524815237479820327005687104703204150761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ce39737efb14f99c
  have hBridge3 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge10 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13388233467767054327524815237479820327005687104703204150761 : Int) * (23745123116246510521 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (317905252001180663023146218628024558074929309169147727497645538496849456656481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P01AtanP3 * (q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (317905252001180663023146218628024558074929309169147727497645538496849456656481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (317905252001180663023146218628024558074929309169147727497645538496849456656481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (317905252001180663023146218628024558074929309169147727497645538496849456656481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P01AtanP3 * (q11EdgeS000G020082P01AtanDown ^ 2)) = q11EdgeS000G020082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P01AtanDown ^ 2) 3 q11EdgeS000G020082P01AtanP3 q11EdgeS000G020082P01AtanP4 q11EdgeS000G020082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b4801b5d31af4fdf : q11EdgeS000G020082P01AtanP5 = N3.frac (7548699348069407210142563056849256948773862638230086039264668595167218554394030980733752049336601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanP5_exact : (q11EdgeS000G020082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G020082P01AtanP5 = N3.frac (7548699348069407210142563056849256948773862638230086039264668595167218554394030980733752049336601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b4801b5d31af4fdf
  have hBridge2 : q11EdgeS000G020082P01AtanP4 = N3.frac (317905252001180663023146218628024558074929309169147727497645538496849456656481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9aaa62c5efb5e27e
  have hBridge3 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge10 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (317905252001180663023146218628024558074929309169147727497645538496849456656481 : Int) * (23745123116246510521 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (7548699348069407210142563056849256948773862638230086039264668595167218554394030980733752049336601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P01AtanP4 * (q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (7548699348069407210142563056849256948773862638230086039264668595167218554394030980733752049336601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7548699348069407210142563056849256948773862638230086039264668595167218554394030980733752049336601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (7548699348069407210142563056849256948773862638230086039264668595167218554394030980733752049336601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P01AtanP4 * (q11EdgeS000G020082P01AtanDown ^ 2)) = q11EdgeS000G020082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P01AtanDown ^ 2) 4 q11EdgeS000G020082P01AtanP4 q11EdgeS000G020082P01AtanP5 q11EdgeS000G020082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_09fb04d5c2f7c425 : q11EdgeS000G020082P01AtanP6 = N3.frac (179244795387437844927138193612212313005173136536551076527744898928598327093652817541005705844465715049935499216879121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanP6_exact : (q11EdgeS000G020082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G020082P01AtanP6 = N3.frac (179244795387437844927138193612212313005173136536551076527744898928598327093652817541005705844465715049935499216879121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_09fb04d5c2f7c425
  have hBridge2 : q11EdgeS000G020082P01AtanP5 = N3.frac (7548699348069407210142563056849256948773862638230086039264668595167218554394030980733752049336601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b4801b5d31af4fdf
  have hBridge3 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4872896789 : Int) * (4872896789 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (23745123116246510521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P01AtanDown ^ 2) = (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanDown) := pow_two q11EdgeS000G020082P01AtanDown
  have hBridge10 : (q11EdgeS000G020082P01AtanDown ^ 2) = N3.frac (23745123116246510521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7548699348069407210142563056849256948773862638230086039264668595167218554394030980733752049336601 : Int) * (23745123116246510521 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (179244795387437844927138193612212313005173136536551076527744898928598327093652817541005705844465715049935499216879121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P01AtanP5 * (q11EdgeS000G020082P01AtanDown ^ 2)) = N3.frac (179244795387437844927138193612212313005173136536551076527744898928598327093652817541005705844465715049935499216879121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179244795387437844927138193612212313005173136536551076527744898928598327093652817541005705844465715049935499216879121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (179244795387437844927138193612212313005173136536551076527744898928598327093652817541005705844465715049935499216879121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P01AtanP5 * (q11EdgeS000G020082P01AtanDown ^ 2)) = q11EdgeS000G020082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P01AtanDown ^ 2) 5 q11EdgeS000G020082P01AtanP5 q11EdgeS000G020082P01AtanP6 q11EdgeS000G020082P01AtanP5_exact hBridge19
def q11EdgeS000G020082P01AtanSeries : QI := ⟨((40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091 : Rat) / (45045 * 2 ^ 494)), ((40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G020082P01AtanShifted : QI := ⟨((40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091 : Rat) / (45045 * 2 ^ 494)), ((40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G020082P01AtanPositive : QI := ⟨((68247344048971402757367952064374873785845878785804714399647844919752083164649526258226074618350653508404351573963852518441609249865711958315186917638321762512579321063 : Rat) / (859165191650390625 * 2 ^ 494)), ((68247344049011369127626720031812344411178853212154700781499796852101884783846660168117393321184160116787857507035440911345933095580864498205150898709052400316382978841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G020082P01AtanValue : QI := ⟨((213452410059 : Rat) / 137438953472), ((853809640237 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4c3ed9ad6d0c0162 : q11EdgeS000G020082P01AtanSeries.lo = N3.frac (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e47908b180f264c6 : q11EdgeS000G020082P01AtanSeries.hi = N3.frac (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanSeries_exact : atser q11EdgeS000G020082P01AtanRatio = q11EdgeS000G020082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082P01AtanRatio q11EdgeS000G020082P01AtanDown q11EdgeS000G020082P01AtanUp q11EdgeS000G020082P01AtanH0 q11EdgeS000G020082P01AtanP6 q11EdgeS000G020082P01AtanSeries
    q11EdgeS000G020082P01AtanDown_exact q11EdgeS000G020082P01AtanUp_exact q11EdgeS000G020082P01AtanH0_exact q11EdgeS000G020082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P01AtanDown = N3.frac (4872896789) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G020082P01AtanUp = N3.frac (19491587157) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P01AtanH0 = N3.frac (8532103263913352269808369774255767078815915515069879099691237534907029591363355947329759983598276002863803949096740413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_99695d90f0bcb737
  have hBridge7 : q11EdgeS000G020082P01AtanP6 = N3.frac (179244795387437844927138193612212313005173136536551076527744898928598327093652817541005705844465715049935499216879121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_09fb04d5c2f7c425
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (4872896789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4872896789 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4872896789 : Int) * (8532103263913352269808369774255767078815915515069879099691237534907029591363355947329759983598276002863803949096740413 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (41576058598139793849775066718295582263093984635479294975503642275284739909282479328007240548216731800290785067879025808874233857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanH0) = N3.frac (41576058598139793849775066718295582263093984635479294975503642275284739909282479328007240548216731800290785067879025808874233857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4872896789 : Int) * (179244795387437844927138193612212313005173136536551076527744898928598327093652817541005705844465715049935499216879121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (873441387888407885482531642612209691229171117418018321946541387400296328365432516876369579840175516287419668791042283322042469 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanP6) = N3.frac (873441387888407885482531642612209691229171117418018321946541387400296328365432516876369579840175516287419668791042283322042469) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (873441387888407885482531642612209691229171117418018321946541387400296328365432516876369579840175516287419668791042283322042469 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (873441387888407885482531642612209691229171117418018321946541387400296328365432516876369579840175516287419668791042283322042469 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanP6) / (13 : Rat)) = N3.frac (873441387888407885482531642612209691229171117418018321946541387400296328365432516876369579840175516287419668791042283322042469) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((41576058598139793849775066718295582263093984635479294975503642275284739909282479328007240548216731800290785067879025808874233857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (873441387888407885482531642612209691229171117418018321946541387400296328365432516876369579840175516287419668791042283322042469 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanH0) - ((q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanP6) / (13 : Rat))) = N3.frac (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((41576058598139793849775066718295582263093984635479294975503642275284739909282479328007240548216731800290785067879025808874233857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (873441387888407885482531642612209691229171117418018321946541387400296328365432516876369579840175516287419668791042283322042469 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (40838176207645375601286143718644291532583296979667888747810801324274110053168669541895105772326046352081491553244704024438599237182672554901591884693261 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanH0) + ((q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanP6) / (13 : Rat))) = N3.frac (40838176207645375601286143718644291532583296979667888747810801324274110053168669541895105772326046352081491553244704024438599237182672554901591884693261) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19491587157 : Int) * 274877906944 - (4872896789 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G020082P01AtanUp - q11EdgeS000G020082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((40838176207645375601286143718644291532583296979667888747810801324274110053168669541895105772326046352081491553244704024438599237182672554901591884693261 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanH0) + ((q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P01AtanUp - q11EdgeS000G020082P01AtanDown)) = N3.frac (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082P01AtanSeries.lo = N3.frac (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4c3ed9ad6d0c0162
  have hBridge52 : q11EdgeS000G020082P01AtanSeries.hi = N3.frac (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e47908b180f264c6
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanH0) - ((q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanP6) / (13 : Rat))) = q11EdgeS000G020082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanH0) + ((q11EdgeS000G020082P01AtanDown * q11EdgeS000G020082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P01AtanUp - q11EdgeS000G020082P01AtanDown)) = q11EdgeS000G020082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cbef154708c364e1 : q11EdgeS000G020082P01AtanShifted.lo = N3.frac (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bfa04ded015d2a4a : q11EdgeS000G020082P01AtanShifted.hi = N3.frac (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanShifted_exact : atanS q11EdgeS000G020082P01AtanReduced = q11EdgeS000G020082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082P01AtanReduced q11EdgeS000G020082P01AtanRatio q11EdgeS000G020082P01AtanIndex q11EdgeS000G020082P01AtanSeries q11EdgeS000G020082P01AtanShifted
    q11EdgeS000G020082P01AtanIndex_exact q11EdgeS000G020082P01AtanRatio_exact q11EdgeS000G020082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P01AtanSeries.lo = N3.frac (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4c3ed9ad6d0c0162
  have hBridge5 : q11EdgeS000G020082P01AtanSeries.hi = N3.frac (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e47908b180f264c6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082P01AtanSeries.lo) = N3.frac (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082P01AtanSeries.hi) = N3.frac (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082P01AtanShifted.lo = N3.frac (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cbef154708c364e1
  have hBridge17 : q11EdgeS000G020082P01AtanShifted.hi = N3.frac (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bfa04ded015d2a4a
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082P01AtanSeries.lo) = q11EdgeS000G020082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082P01AtanSeries.hi) = q11EdgeS000G020082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_33c1ace0ec6a8ac8 : q11EdgeS000G020082P01AtanPositive.lo = N3.frac (68247344048971402757367952064374873785845878785804714399647844919752083164649526258226074618350653508404351573963852518441609249865711958315186917638321762512579321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4cb9e56881e4dca8 : q11EdgeS000G020082P01AtanPositive.hi = N3.frac (68247344049011369127626720031812344411178853212154700781499796852101884783846660168117393321184160116787857507035440911345933095580864498205150898709052400316382978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P01AtanPositive_exact : atanP q11EdgeS000G020082P01AtanMagnitude = q11EdgeS000G020082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082P01AtanMagnitude q11EdgeS000G020082P01AtanReduced q11EdgeS000G020082P01AtanShifted q11EdgeS000G020082P01AtanPositive
    q11EdgeS000G020082P01AtanReduced_exact q11EdgeS000G020082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P01AtanMagnitude = N3.frac (5078175343662997718287) (90023329275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (90023329275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90023329274999999999 rfl
  have hInt7 : (1 : Int) * 90023329275000000000 < (5078175343662997718287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4988152014387997718286 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082P01AtanShifted.lo = N3.frac (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cbef154708c364e1
  have hBridge24 : q11EdgeS000G020082P01AtanShifted.hi = N3.frac (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bfa04ded015d2a4a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (40838176209740764422783462911271126151867467491665314353709056813898412518582550932811458377524656008363186261128515082726871876223700787244692504182541 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68247344048971402757367952064374873785845878785804714399647844919752083164649526258226074618350653508404351573963852518441609249865711958315186917638321762512579321063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P01AtanShifted.hi) = N3.frac (68247344048971402757367952064374873785845878785804714399647844919752083164649526258226074618350653508404351573963852518441609249865711958315186917638321762512579321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (40838176207645375601280090769826224865936903035384586134650583168430403186197580010080421718770473904739538312056411608110727418877950631878170130383091 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68247344049011369127626720031812344411178853212154700781499796852101884783846660168117393321184160116787857507035440911345933095580864498205150898709052400316382978841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P01AtanShifted.lo) = N3.frac (68247344049011369127626720031812344411178853212154700781499796852101884783846660168117393321184160116787857507035440911345933095580864498205150898709052400316382978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082P01AtanPositive.lo = N3.frac (68247344048971402757367952064374873785845878785804714399647844919752083164649526258226074618350653508404351573963852518441609249865711958315186917638321762512579321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33c1ace0ec6a8ac8
  have hBridge46 : q11EdgeS000G020082P01AtanPositive.hi = N3.frac (68247344049011369127626720031812344411178853212154700781499796852101884783846660168117393321184160116787857507035440911345933095580864498205150898709052400316382978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4cb9e56881e4dca8
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68247344048971402757367952064374873785845878785804714399647844919752083164649526258226074618350653508404351573963852518441609249865711958315186917638321762512579321063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68247344048971402757367952064374873785845878785804714399647844919752083164649526258226074618350653508404351573963852518441609249865711958315186917638321762512579321063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P01AtanShifted.hi) = q11EdgeS000G020082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68247344049011369127626720031812344411178853212154700781499796852101884783846660168117393321184160116787857507035440911345933095580864498205150898709052400316382978841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68247344049011369127626720031812344411178853212154700781499796852101884783846660168117393321184160116787857507035440911345933095580864498205150898709052400316382978841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P01AtanShifted.lo) = q11EdgeS000G020082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082P01AtanValue_exact : atanI q11EdgeS000G020082P01AtanArgument = q11EdgeS000G020082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082P01AtanArgument q11EdgeS000G020082P01AtanMagnitude q11EdgeS000G020082P01AtanPositive q11EdgeS000G020082P01AtanValue
    q11EdgeS000G020082P01AtanMagnitude_exact q11EdgeS000G020082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P01AtanArgument = N3.frac (5078175343662997718287) (90023329275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (90023329275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90023329274999999999 rfl
  have hInt7 : (0 : Int) * 90023329275000000000 ≤ (5078175343662997718287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078175343662997718287 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P01AtanPositive.lo = N3.frac (68247344048971402757367952064374873785845878785804714399647844919752083164649526258226074618350653508404351573963852518441609249865711958315186917638321762512579321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33c1ace0ec6a8ac8
  have hBridge10 : q11EdgeS000G020082P01AtanPositive.hi = N3.frac (68247344049011369127626720031812344411178853212154700781499796852101884783846660168117393321184160116787857507035440911345933095580864498205150898709052400316382978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4cb9e56881e4dca8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707619280472 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68247344048971402757367952064374873785845878785804714399647844919752083164649526258226074618350653508404351573963852518441609249865711958315186917638321762512579321063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8129305539071652905029779523164501964132856815555583855825233074076827976009526249657270588804225713969406072402463185351121501337643125537694493851384978296052645888 rfl
  have hInt13 : (68247344048971402757367952064374873785845878785804714399647844919752083164649526258226074618350653508404351573963852518441609249865711958315186917638321762512579321063 : Int) * 1099511627776 < ((1707619280472 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35814183038735806489527735231845865611631394227051799109940618565399693891220580737317475790100460486310095212711212229750582893810338378094130811748615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G020082P01AtanPositive.lo) = N3.frac (1707619280472) 1099511627776 := root129_rdn_cert (1707619280472 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707619280474 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68247344049011369127626720031812344411178853212154700781499796852101884783846660168117393321184160116787857507035440911345933095580864498205150898709052400316382978841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8129305780780475723932555524197467912221958758420575470898392388721501607230553466344198707701116054985770207389747601169069068744730374994164149546226466087675887615 rfl
  have hInt17 : (68247344049011369127626720031812344411178853212154700781499796852101884783846660168117393321184160116787857507035440911345933095580864498205150898709052400316382978841 : Int) * 1099511627776 ≤ (1707619280474 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35814182797026983670624959230812899663542292284186807494867459250755020259999553520630547671203570145293731077723927813932635326403251128637661156053773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G020082P01AtanPositive.hi) = N3.frac (1707619280474) 1099511627776 := root129_rup_cert (1707619280474 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082P01AtanValue.lo = N3.frac (213452410059) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G020082P01AtanValue.hi = N3.frac (853809640237) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707619280472 : Int) * 137438953472 = (213452410059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082P01AtanPositive.lo) = q11EdgeS000G020082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707619280474 : Int) * 549755813888 = (853809640237 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082P01AtanPositive.hi) = q11EdgeS000G020082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082P01 : EV := ⟨⟨((-589242750201 : Rat) / 1099511627776), ((-294621375099 : Rat) / 549755813888)⟩, ⟨((194770556223 : Rat) / 274877906944), ((779082224893 : Rat) / 1099511627776)⟩, ⟨((213452410059 : Rat) / 137438953472), ((853809640237 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G020082P01AtU_exact : edge q11EdgeS000G020082P01U q11EdgeS000G020082Y = q11EdgeS000G020082P01 := by
  refine q11Edge082_exact q11EdgeS000G020082P01U q11EdgeS000G020082Y q11EdgeS000G020082P01LogArgument q11EdgeS000G020082P01AtanArgument q11EdgeS000G020082P01LogValue q11EdgeS000G020082P01AtanValue q11EdgeS000G020082P01
    q11EdgeS000G020082P01LogArgument_exact q11EdgeS000G020082P01AtanArgument_exact q11EdgeS000G020082P01LogValue_exact q11EdgeS000G020082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P01U = N3.frac (5078175343662997718287) (2500618157534277002500) := rfl
  have hBridge5 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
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
  have hInt17 : 0 < (2500618157534277002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500618157534277002499 rfl
  have hInt18 : (0 : Int) * 2500618157534277002500 ≤ (5078175343662997718287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078175343662997718287 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082P01LogValue.lo = N3.frac (194770556223) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G020082P01LogValue.hi = N3.frac (779082224893) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (194770556223 : Int) * (274877906944 : Int) = (194770556223 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.lo) = N3.frac (194770556223) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (779082224893 : Int) * (1099511627776 : Int) = (779082224893 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.hi) = N3.frac (779082224893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082P01AtanValue.lo = N3.frac (213452410059) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G020082P01AtanValue.hi = N3.frac (853809640237) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((194770556223 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80107350721 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.lo) - (1 : Rat)) = N3.frac (-80107350721) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (18577423924572533145500385280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5078175343662997718287 : Int) * (-80107350721 : Int) * (18577423924572533145500385280000 : Int) = (-10994572250744499001325390927971 : Int) * 2500618157534277002500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.lo) - (1 : Rat))) = N3.frac (-10994572250744499001325390927971) (18577423924572533145500385280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074007320639349572474241024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (213452410059 : Int) * (1074007320639349572474241024 : Int) = (60049051860261497428828125 : Int) * 1000247263013710801 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082P01AtanValue.lo) = N3.frac (60049051860261497428828125) (1074007320639349572474241024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18577423924572533145500385280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074007320639349572474241024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687364685209183726383514255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10994572250744499001325390927971 : Int) * 1074007320639349572474241024 + (60049051860261497428828125 : Int) * 18577423924572533145500385280000) * (687364685209183726383514255360000 : Int) = (-368367780086979104694589464334927 : Int) * 18577423924572533145500385280000 * 1074007320639349572474241024 := rfl
  have hBridge57 : ((q11EdgeS000G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P01AtanValue.lo)) = N3.frac (-368367780086979104694589464334927) (687364685209183726383514255360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((779082224893 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320429402883 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320429402883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749458740836734905534057021440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5078175343662997718287 : Int) * (-320429402883 : Int) * (2749458740836734905534057021440000 : Int) = (-1627196693105107676852494859621421 : Int) * 2500618157534277002500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1627196693105107676852494859621421) (2749458740836734905534057021440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296029282557398289896964096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (853809640237 : Int) * (4296029282557398289896964096 : Int) = (240196207441327312619296875 : Int) * 1000247263013710801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082P01AtanValue.hi) = N3.frac (240196207441327312619296875) (4296029282557398289896964096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749458740836734905534057021440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296029282557398289896964096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749458740836734905534057021440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1627196693105107676852494859621421 : Int) * 4296029282557398289896964096 + (240196207441327312619296875 : Int) * 2749458740836734905534057021440000) * (2749458740836734905534057021440000 : Int) = (-1473471120342658196776144859621421 : Int) * 2749458740836734905534057021440000 * 4296029282557398289896964096 := rfl
  have hBridge77 : ((q11EdgeS000G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P01AtanValue.hi)) = N3.frac (-1473471120342658196776144859621421) (2749458740836734905534057021440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687364685209183726383514255360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-589242750201 : Int) * 687364685209183726383514255360000 ≤ (-368367780086979104694589464334927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38051651268238224659522307227648 rfl
  have hInt80 : (-368367780086979104694589464334927 : Int) * 1099511627776 < ((-589242750201 : Int)+1) * 687364685209183726383514255360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649313033940945501723991948132351 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P01AtanValue.lo))) = N3.frac (-589242750201) 1099511627776 := root129_rdn_cert (-589242750201 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749458740836734905534057021440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-589242750198 : Int)-1) * 2749458740836734905534057021440000 < (-1473471120342658196776144859621421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434765356260274083068288438370303 rfl
  have hInt84 : (-1473471120342658196776144859621421 : Int) * 1099511627776 ≤ (-589242750198 : Int) * 2749458740836734905534057021440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2314693384576460822465768583069696 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P01AtanValue.hi))) = N3.frac (-589242750198) 1099511627776 := root129_rup_cert (-589242750198 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082P01.g.lo = N3.frac (-589242750201) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-589242750201 : Int) * 1099511627776 = (-589242750201 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P01AtanValue.lo))) = q11EdgeS000G020082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082P01.g.hi = N3.frac (-294621375099) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-589242750198 : Int) * 549755813888 = (-294621375099 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P01AtanValue.hi))) = q11EdgeS000G020082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082P01.l.lo = N3.frac (194770556223) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (194770556223 : Int) * 274877906944 = (194770556223 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.lo) = q11EdgeS000G020082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082P01.l.hi = N3.frac (779082224893) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (779082224893 : Int) * 1099511627776 = (779082224893 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P01LogValue.hi) = q11EdgeS000G020082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082P01.a.lo = N3.frac (213452410059) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (213452410059 : Int) * 137438953472 = (213452410059 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G020082P01AtanValue.lo = q11EdgeS000G020082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082P01.a.hi = N3.frac (853809640237) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (853809640237 : Int) * 549755813888 = (853809640237 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G020082P01AtanValue.hi = q11EdgeS000G020082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082P01_exact : edge (q11EdgeS000G020082X - pinnedEdge 1) q11EdgeS000G020082Y = q11EdgeS000G020082P01 := by
  rw [q11EdgeS000G020082P01U_exact]
  exact q11EdgeS000G020082P01AtU_exact

end Li2Lean.P0.Q11Data
end
