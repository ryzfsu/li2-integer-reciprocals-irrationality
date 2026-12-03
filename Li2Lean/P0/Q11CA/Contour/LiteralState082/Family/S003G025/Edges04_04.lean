/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G025.Coordinates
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
def q11EdgeS003G025082P04U : Rat := ((8169984499049138262211 : Rat) / 5124434015719686445000)
def q11EdgeS003G025082P04LogArgument : Rat := ((70011368823881237113268249503391116990608521 : Rat) / 26259823981464991623302801929116738025000000)
def q11EdgeS003G025082P04AtanArgument : Rat := ((8169984499049138262211 : Rat) / 1806300669650000000000)
theorem q11EdgeS003G025082P04U_exact : q11EdgeS003G025082X - pinnedEdge 4 = q11EdgeS003G025082P04U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 32 - (24 : Int) * 5124434015719686445000) * (5124434015719686445000 : Int) = (8169984499049138262211 : Int) * 5124434015719686445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G025082X - pinnedEdge 4) = N3.frac (8169984499049138262211) (5124434015719686445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082P04U = N3.frac (8169984499049138262211) (5124434015719686445000) := rfl
  have hInt9 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8169984499049138262211 : Int) * 5124434015719686445000 = (8169984499049138262211 : Int) * 5124434015719686445000 := rfl
  have hBridge12 : (q11EdgeS003G025082X - pinnedEdge 4) = q11EdgeS003G025082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082P04LogArgument_exact : q11EdgeS003G025082P04U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082P04LogArgument := by
  have hBridge1 : q11EdgeS003G025082P04U = N3.frac (8169984499049138262211) (5124434015719686445000) := rfl
  have hInt2 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8169984499049138262211 : Int) * (8169984499049138262211 : Int) * (26259823981464991623302801929116738025000000 : Int) = (66748646714703198682145749503391116990608521 : Int) * 5124434015719686445000 * 5124434015719686445000 := rfl
  have hBridge6 : (q11EdgeS003G025082P04U * q11EdgeS003G025082P04U) = N3.frac (66748646714703198682145749503391116990608521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04U ^ 2) = (q11EdgeS003G025082P04U * q11EdgeS003G025082P04U) := pow_two q11EdgeS003G025082P04U
  have hBridge8 : (q11EdgeS003G025082P04U ^ 2) = N3.frac (66748646714703198682145749503391116990608521) (26259823981464991623302801929116738025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt10 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361260133930000000 : Int) * (361260133930000000 : Int) * (1050392959258599664932112077164669521 : Int) = (130508884367121537244900000000000000 : Int) * 1024886803143937289 * 1024886803143937289 := rfl
  have hBridge14 : (q11EdgeS003G025082Y * q11EdgeS003G025082Y) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G025082Y ^ 2) = (q11EdgeS003G025082Y * q11EdgeS003G025082Y) := pow_two q11EdgeS003G025082Y
  have hBridge16 : (q11EdgeS003G025082Y ^ 2) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := hBridge15.trans hBridge14
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((66748646714703198682145749503391116990608521 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 26259823981464991623302801929116738025000000) * (26259823981464991623302801929116738025000000 : Int) = (70011368823881237113268249503391116990608521 : Int) * 26259823981464991623302801929116738025000000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082P04U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (70011368823881237113268249503391116990608521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082P04LogArgument = N3.frac (70011368823881237113268249503391116990608521) (26259823981464991623302801929116738025000000) := rfl
  have hInt23 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70011368823881237113268249503391116990608521 : Int) * 26259823981464991623302801929116738025000000 = (70011368823881237113268249503391116990608521 : Int) * 26259823981464991623302801929116738025000000 := rfl
  have hBridge26 : ((q11EdgeS003G025082P04U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082P04AtanArgument_exact : q11EdgeS003G025082P04U / q11EdgeS003G025082Y = q11EdgeS003G025082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G025082P04U = N3.frac (8169984499049138262211) (5124434015719686445000) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8169984499049138262211 : Int) * 1024886803143937289 * (1806300669650000000000 : Int) = (8169984499049138262211 : Int) * 5124434015719686445000 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082P04U / q11EdgeS003G025082Y) = N3.frac (8169984499049138262211) (1806300669650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082P04AtanArgument = N3.frac (8169984499049138262211) (1806300669650000000000) := rfl
  have hInt10 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8169984499049138262211 : Int) * 1806300669650000000000 = (8169984499049138262211 : Int) * 1806300669650000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082P04U / q11EdgeS003G025082Y) = q11EdgeS003G025082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082P04LogK : Int := 1
def q11EdgeS003G025082P04LogDown : Rat := ((1465705066277 : Rat) / 1099511627776)
def q11EdgeS003G025082P04LogUp : Rat := ((732852533139 : Rat) / 549755813888)
def q11EdgeS003G025082P04LogY : Rat := ((366193438501 : Rat) / 2565216694053)
theorem q11EdgeS003G025082P04LogK_exact : logRed q11EdgeS003G025082P04LogArgument = q11EdgeS003G025082P04LogK := by
  have hBridge1 : q11EdgeS003G025082P04LogArgument = N3.frac (70011368823881237113268249503391116990608521) (26259823981464991623302801929116738025000000) := rfl
  have hInt2 : (26259823981464991623302801929116738025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12834005239565257062206541075527124506266119 : Int) * 70011368823881237113268249503391116990608521 + (34216766835491187831542805536086789865423575 : Int) * 26259823981464991623302801929116738025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082P04LogArgument.num = (70011368823881237113268249503391116990608521 : Int) ∧ q11EdgeS003G025082P04LogArgument.den = (26259823981464991623302801929116738025000000 : Nat) := N3.canonical hInt2 (-12834005239565257062206541075527124506266119) (34216766835491187831542805536086789865423575) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 70011368823881237113268249503391116990608521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (70011368823881237113268249503391116990608521 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 70011368823881237113268249503391116990608521 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26259823981464991623302801929116738025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26259823981464991623302801929116738025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26259823981464991623302801929116738025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52519647962929983246605603858233476050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70011368823881237113268249503391116990608521 : Int) * 1 * (52519647962929983246605603858233476050000000 : Int) = (70011368823881237113268249503391116990608521 : Int) * 26259823981464991623302801929116738025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082P04LogArgument / pow2z (1 : Int)) = N3.frac (70011368823881237113268249503391116990608521) (52519647962929983246605603858233476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (52519647962929983246605603858233476050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52519647962929983246605603858233476049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (70011368823881237113268249503391116990608521 : Int) * 3 ≤ (4 : Int) * 52519647962929983246605603858233476050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44485380076221646617666922760553228174437 rfl
  have hBridge42 : (q11EdgeS003G025082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (52519647962929983246605603858233476050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52519647962929983246605603858233476049999999 rfl
  have hInt45 : (2 : Int) * 52519647962929983246605603858233476050000000 ≤ (70011368823881237113268249503391116990608521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104994810545783744846593540793706398871825563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G025082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G025082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 70011368823881237113268249503391116990608521 : Int) - (Nat.log2 26259823981464991623302801929116738025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G025082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G025082P04LogDown_exact : rdn (q11EdgeS003G025082P04LogArgument / pow2z q11EdgeS003G025082P04LogK) = q11EdgeS003G025082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G025082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P04LogArgument = N3.frac (70011368823881237113268249503391116990608521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52519647962929983246605603858233476050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70011368823881237113268249503391116990608521 : Int) * 1 * (52519647962929983246605603858233476050000000 : Int) = (70011368823881237113268249503391116990608521 : Int) * 26259823981464991623302801929116738025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P04LogArgument / pow2z q11EdgeS003G025082P04LogK) = N3.frac (70011368823881237113268249503391116990608521) (52519647962929983246605603858233476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52519647962929983246605603858233476050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465705066277 : Int) * 52519647962929983246605603858233476050000000 ≤ (70011368823881237113268249503391116990608521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20558546937630060499966748317483263635879296 rfl
  have hInt18 : (70011368823881237113268249503391116990608521 : Int) * 1099511627776 < ((1465705066277 : Int)+1) * 52519647962929983246605603858233476050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31961101025299922746638855540750212414120703 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082P04LogArgument / pow2z q11EdgeS003G025082P04LogK)) = N3.frac (1465705066277) 1099511627776 := root129_rdn_cert (1465705066277 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P04LogDown = N3.frac (1465705066277) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465705066277 : Int) * 1099511627776 = (1465705066277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082P04LogArgument / pow2z q11EdgeS003G025082P04LogK)) = q11EdgeS003G025082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P04LogUp_exact : rup (q11EdgeS003G025082P04LogArgument / pow2z q11EdgeS003G025082P04LogK) = q11EdgeS003G025082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G025082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P04LogArgument = N3.frac (70011368823881237113268249503391116990608521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52519647962929983246605603858233476050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70011368823881237113268249503391116990608521 : Int) * 1 * (52519647962929983246605603858233476050000000 : Int) = (70011368823881237113268249503391116990608521 : Int) * 26259823981464991623302801929116738025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P04LogArgument / pow2z q11EdgeS003G025082P04LogK) = N3.frac (70011368823881237113268249503391116990608521) (52519647962929983246605603858233476050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52519647962929983246605603858233476050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465705066278 : Int)-1) * 52519647962929983246605603858233476050000000 < (70011368823881237113268249503391116990608521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20558546937630060499966748317483263635879295 rfl
  have hInt18 : (70011368823881237113268249503391116990608521 : Int) * 1099511627776 ≤ (1465705066278 : Int) * 52519647962929983246605603858233476050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31961101025299922746638855540750212414120704 rfl
  have hBridge19 : (rup (q11EdgeS003G025082P04LogArgument / pow2z q11EdgeS003G025082P04LogK)) = N3.frac (1465705066278) 1099511627776 := root129_rup_cert (1465705066278 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P04LogUp = N3.frac (732852533139) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465705066278 : Int) * 549755813888 = (732852533139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082P04LogArgument / pow2z q11EdgeS003G025082P04LogK)) = q11EdgeS003G025082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P04LogY_exact : logCoordinate q11EdgeS003G025082P04LogDown = q11EdgeS003G025082P04LogY := by
  have hBridge1 : q11EdgeS003G025082P04LogDown = N3.frac (1465705066277) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1465705066277 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (366193438501 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082P04LogDown - (1 : Rat)) = N3.frac (366193438501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1465705066277 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2565216694053 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082P04LogDown + (1 : Rat)) = N3.frac (2565216694053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (366193438501 : Int) * 1099511627776 * (2565216694053 : Int) = (366193438501 : Int) * 1099511627776 * (2565216694053 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082P04LogDown - (1 : Rat)) / (q11EdgeS003G025082P04LogDown + (1 : Rat))) = N3.frac (366193438501) (2565216694053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082P04LogDown = ((q11EdgeS003G025082P04LogDown - (1 : Rat)) / (q11EdgeS003G025082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082P04LogDown = N3.frac (366193438501) (2565216694053) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt23 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (366193438501 : Int) * 2565216694053 = (366193438501 : Int) * 2565216694053 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082P04LogDown = q11EdgeS003G025082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082P04LogH0 : Rat := ((434795556539441766575390289507862066181194128633193133388920875497035224803605290940974334852757069170991243881841444312710788 : Rat) / 431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715)
def q11EdgeS003G025082P04LogH1 : Rat := ((22145975004007777846725883222907101882194275465085933963106205326218097420350904377798224167626783073 : Rat) / 65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635)
def q11EdgeS003G025082P04LogH2 : Rat := ((2024038859046195590686758135507980959837993300337643708638644885190726314528 : Rat) / 9972691620536078208589939515631471694985388041965714805914595299530282459515)
def q11EdgeS003G025082P04LogH3 : Rat := ((43998591132073110028085681216752447050949939289525 : Rat) / 303105816441237488465089890720563097961973137097367)
def q11EdgeS003G025082P04LogH4 : Rat := ((743339214864049491751292 : Rat) / 6580336687448202605566809)
def q11EdgeS003G025082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P04LogP1 : Rat := ((134097634401185669127001 : Rat) / 6580336687448202605566809)
def q11EdgeS003G025082P04LogP2 : Rat := ((17982175551994054210225300344147523313467254001 : Rat) / 43300830920176784066441412960080442565996162442481)
def q11EdgeS003G025082P04LogP3 : Rat := ((2411367202909237782844884582719869261341376842224670248317766394381001 : Rat) / 284934046301030805959712557589470619856725372627591851597559865700865213129)
def q11EdgeS003G025082P04LogP4 : Rat := ((323358637582732668232952163873189604940546076938501798618232935866337710373698376927450508001 : Rat) / 1874961958377737840340690589946827468209872620630567540881335758446668782857572012819339711633435361)
def q11EdgeS003G025082P04LogP5 : Rat := ((43361628363034781451169864695411595362638300171412690818402114214175350105775198179772481682055633718934179635635001 : Rat) / 12337880962282758149945543854656680985779572396466547588606192809550034764870174553657876413840934389979560663510551268533049)
def q11EdgeS003G025082P04LogP6 : Rat := ((5814691787266321141569419218244978873843374152867548358262688977859076558962337834597723736015162013514714145721950083714397863905949762001 : Rat) / 81187410741477967116103170198705854908391995100835803262287846815116269033923510407172394589304966404778300335716233890713293330334982144358593970641)
theorem q11EdgeS003G025082P04LogH6_exact : hsum (q11EdgeS003G025082P04LogY ^ 2) 6 0 = q11EdgeS003G025082P04LogH6 := by
  have hBridge1 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt2 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge6 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge8 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082P04LogH5_exact : hsum (q11EdgeS003G025082P04LogY ^ 2) 5 1 = q11EdgeS003G025082P04LogH5 := by
  have hBridge1 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt2 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge6 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge8 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134097634401185669127001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6580336687448202605566809 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH6)) = q11EdgeS003G025082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P04LogY ^ 2) 5 0 q11EdgeS003G025082P04LogH6 q11EdgeS003G025082P04LogH5 q11EdgeS003G025082P04LogH6_exact hBridge32
theorem q11EdgeS003G025082P04LogH4_exact : hsum (q11EdgeS003G025082P04LogY ^ 2) 4 2 = q11EdgeS003G025082P04LogH4 := by
  have hBridge1 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt2 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge6 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge8 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P04LogH4 = N3.frac (743339214864049491751292) (6580336687448202605566809) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134097634401185669127001 : Int) * (1 : Int) * (6580336687448202605566809 : Int) = (12190694036471424466091 : Int) * 6580336687448202605566809 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH5) = N3.frac (12190694036471424466091) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6580336687448202605566809 + (12190694036471424466091 : Int) * 9) * (6580336687448202605566809 : Int) = (743339214864049491751292 : Int) * 9 * 6580336687448202605566809 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH5)) = N3.frac (743339214864049491751292) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (743339214864049491751292 : Int) * 6580336687448202605566809 = (743339214864049491751292 : Int) * 6580336687448202605566809 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH5)) = q11EdgeS003G025082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P04LogY ^ 2) 4 1 q11EdgeS003G025082P04LogH5 q11EdgeS003G025082P04LogH4 q11EdgeS003G025082P04LogH5_exact hBridge32
theorem q11EdgeS003G025082P04LogH3_exact : hsum (q11EdgeS003G025082P04LogY ^ 2) 3 3 = q11EdgeS003G025082P04LogH3 := by
  have hBridge1 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt2 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge6 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge8 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P04LogH3 = N3.frac (43998591132073110028085681216752447050949939289525) (303105816441237488465089890720563097961973137097367) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P04LogH4 = N3.frac (743339214864049491751292) (6580336687448202605566809) := rfl
  have hInt19 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43300830920176784066441412960080442565996162442481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134097634401185669127001 : Int) * (743339214864049491751292 : Int) * (43300830920176784066441412960080442565996162442481 : Int) = (99680030270903708806324036667429212136253835292 : Int) * 6580336687448202605566809 * 6580336687448202605566809 := rfl
  have hBridge23 : ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH4) = N3.frac (99680030270903708806324036667429212136253835292) (43300830920176784066441412960080442565996162442481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43300830920176784066441412960080442565996162442481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (303105816441237488465089890720563097961973137097367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43300830920176784066441412960080442565996162442481 + (99680030270903708806324036667429212136253835292 : Int) * 7) * (303105816441237488465089890720563097961973137097367 : Int) = (43998591132073110028085681216752447050949939289525 : Int) * 7 * 43300830920176784066441412960080442565996162442481 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH4)) = N3.frac (43998591132073110028085681216752447050949939289525) (303105816441237488465089890720563097961973137097367) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (303105816441237488465089890720563097961973137097367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (303105816441237488465089890720563097961973137097367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43998591132073110028085681216752447050949939289525 : Int) * 303105816441237488465089890720563097961973137097367 = (43998591132073110028085681216752447050949939289525 : Int) * 303105816441237488465089890720563097961973137097367 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH4)) = q11EdgeS003G025082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P04LogY ^ 2) 3 2 q11EdgeS003G025082P04LogH4 q11EdgeS003G025082P04LogH3 q11EdgeS003G025082P04LogH4_exact hBridge32
theorem q11EdgeS003G025082P04LogH2_exact : hsum (q11EdgeS003G025082P04LogY ^ 2) 2 4 = q11EdgeS003G025082P04LogH2 := by
  have hBridge1 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt2 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge6 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge8 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P04LogH2 = N3.frac (2024038859046195590686758135507980959837993300337643708638644885190726314528) (9972691620536078208589939515631471694985388041965714805914595299530282459515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P04LogH3 = N3.frac (43998591132073110028085681216752447050949939289525) (303105816441237488465089890720563097961973137097367) := rfl
  have hInt19 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303105816441237488465089890720563097961973137097367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1994538324107215641717987903126294338997077608393142961182919059906056491903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134097634401185669127001 : Int) * (43998591132073110028085681216752447050949939289525 : Int) * (1994538324107215641717987903126294338997077608393142961182919059906056491903 : Int) = (5900106987795989793754046476337324168183138388900149491145165056933964525 : Int) * 6580336687448202605566809 * 303105816441237488465089890720563097961973137097367 := rfl
  have hBridge23 : ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH3) = N3.frac (5900106987795989793754046476337324168183138388900149491145165056933964525) (1994538324107215641717987903126294338997077608393142961182919059906056491903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1994538324107215641717987903126294338997077608393142961182919059906056491903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9972691620536078208589939515631471694985388041965714805914595299530282459515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1994538324107215641717987903126294338997077608393142961182919059906056491903 + (5900106987795989793754046476337324168183138388900149491145165056933964525 : Int) * 5) * (9972691620536078208589939515631471694985388041965714805914595299530282459515 : Int) = (2024038859046195590686758135507980959837993300337643708638644885190726314528 : Int) * 5 * 1994538324107215641717987903126294338997077608393142961182919059906056491903 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH3)) = N3.frac (2024038859046195590686758135507980959837993300337643708638644885190726314528) (9972691620536078208589939515631471694985388041965714805914595299530282459515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9972691620536078208589939515631471694985388041965714805914595299530282459515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9972691620536078208589939515631471694985388041965714805914595299530282459515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2024038859046195590686758135507980959837993300337643708638644885190726314528 : Int) * 9972691620536078208589939515631471694985388041965714805914595299530282459515 = (2024038859046195590686758135507980959837993300337643708638644885190726314528 : Int) * 9972691620536078208589939515631471694985388041965714805914595299530282459515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH3)) = q11EdgeS003G025082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P04LogY ^ 2) 2 3 q11EdgeS003G025082P04LogH3 q11EdgeS003G025082P04LogH2 q11EdgeS003G025082P04LogH3_exact hBridge32
theorem q11EdgeS003G025082P04LogH1_exact : hsum (q11EdgeS003G025082P04LogY ^ 2) 1 5 = q11EdgeS003G025082P04LogH1 := by
  have hBridge1 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt2 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge6 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge8 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P04LogH1 = N3.frac (22145975004007777846725883222907101882194275465085933963106205326218097420350904377798224167626783073) (65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P04LogH2 = N3.frac (2024038859046195590686758135507980959837993300337643708638644885190726314528) (9972691620536078208589939515631471694985388041965714805914595299530282459515) := rfl
  have hInt19 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9972691620536078208589939515631471694985388041965714805914595299530282459515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134097634401185669127001 : Int) * (2024038859046195590686758135507980959837993300337643708638644885190726314528 : Int) * (65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 : Int) = (271418822934169709417826340194114753079094891062645986157288144340294953679230894905927531903370528 : Int) * 6580336687448202605566809 * 9972691620536078208589939515631471694985388041965714805914595299530282459515 := rfl
  have hBridge23 : ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH2) = N3.frac (271418822934169709417826340194114753079094891062645986157288144340294953679230894905927531903370528) (65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 + (271418822934169709417826340194114753079094891062645986157288144340294953679230894905927531903370528 : Int) * 3) * (65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 : Int) = (22145975004007777846725883222907101882194275465085933963106205326218097420350904377798224167626783073 : Int) * 3 * 65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH2)) = N3.frac (22145975004007777846725883222907101882194275465085933963106205326218097420350904377798224167626783073) (65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22145975004007777846725883222907101882194275465085933963106205326218097420350904377798224167626783073 : Int) * 65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 = (22145975004007777846725883222907101882194275465085933963106205326218097420350904377798224167626783073 : Int) * 65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH2)) = q11EdgeS003G025082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P04LogY ^ 2) 1 4 q11EdgeS003G025082P04LogH2 q11EdgeS003G025082P04LogH1 q11EdgeS003G025082P04LogH2_exact hBridge32
theorem q11EdgeS003G025082P04LogH0_exact : hsum (q11EdgeS003G025082P04LogY ^ 2) 0 6 = q11EdgeS003G025082P04LogH0 := by
  have hBridge1 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt2 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge6 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge8 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P04LogH0 = N3.frac (434795556539441766575390289507862066181194128633193133388920875497035224803605290940974334852757069170991243881841444312710788) (431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P04LogH1 = N3.frac (22145975004007777846725883222907101882194275465085933963106205326218097420350904377798224167626783073) (65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635) := rfl
  have hInt19 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134097634401185669127001 : Int) * (22145975004007777846725883222907101882194275465085933963106205326218097420350904377798224167626783073 : Int) * (431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 : Int) = (2969722859545231327296254594878231678909094756863967787704127162784008033149181562948660368324365521706620658972149914054073 : Int) * 6580336687448202605566809 * 65623668543220824411924170648138961387345541722069863930846751545633407400015020448676889907170237635 := rfl
  have hBridge23 : ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH1) = N3.frac (2969722859545231327296254594878231678909094756863967787704127162784008033149181562948660368324365521706620658972149914054073) (431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 + (2969722859545231327296254594878231678909094756863967787704127162784008033149181562948660368324365521706620658972149914054073 : Int) * 1) * (431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 : Int) = (434795556539441766575390289507862066181194128633193133388920875497035224803605290940974334852757069170991243881841444312710788 : Int) * 1 * 431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH1)) = N3.frac (434795556539441766575390289507862066181194128633193133388920875497035224803605290940974334852757069170991243881841444312710788) (431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (434795556539441766575390289507862066181194128633193133388920875497035224803605290940974334852757069170991243881841444312710788 : Int) * 431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 = (434795556539441766575390289507862066181194128633193133388920875497035224803605290940974334852757069170991243881841444312710788 : Int) * 431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P04LogY ^ 2) * q11EdgeS003G025082P04LogH1)) = q11EdgeS003G025082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P04LogY ^ 2) 0 5 q11EdgeS003G025082P04LogH1 q11EdgeS003G025082P04LogH0 q11EdgeS003G025082P04LogH1_exact hBridge32
theorem q11EdgeS003G025082P04LogP0_exact : (q11EdgeS003G025082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P04LogP0 := by
  have hBridge1 : q11EdgeS003G025082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082P04LogP1_exact : (q11EdgeS003G025082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P04LogP1 := by
  have hBridge1 : q11EdgeS003G025082P04LogP1 = N3.frac (134097634401185669127001) (6580336687448202605566809) := rfl
  have hBridge2 : q11EdgeS003G025082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt4 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge8 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge10 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134097634401185669127001 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 1 * 6580336687448202605566809 := rfl
  have hBridge15 : (q11EdgeS003G025082P04LogP0 * (q11EdgeS003G025082P04LogY ^ 2)) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134097634401185669127001 : Int) * 6580336687448202605566809 = (134097634401185669127001 : Int) * 6580336687448202605566809 := rfl
  have hBridge19 : (q11EdgeS003G025082P04LogP0 * (q11EdgeS003G025082P04LogY ^ 2)) = q11EdgeS003G025082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P04LogY ^ 2) 0 q11EdgeS003G025082P04LogP0 q11EdgeS003G025082P04LogP1 q11EdgeS003G025082P04LogP0_exact hBridge19
theorem q11EdgeS003G025082P04LogP2_exact : (q11EdgeS003G025082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P04LogP2 := by
  have hBridge1 : q11EdgeS003G025082P04LogP2 = N3.frac (17982175551994054210225300344147523313467254001) (43300830920176784066441412960080442565996162442481) := rfl
  have hBridge2 : q11EdgeS003G025082P04LogP1 = N3.frac (134097634401185669127001) (6580336687448202605566809) := rfl
  have hBridge3 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt4 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge8 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge10 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge9.trans hBridge8
  have hInt11 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43300830920176784066441412960080442565996162442481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134097634401185669127001 : Int) * (134097634401185669127001 : Int) * (43300830920176784066441412960080442565996162442481 : Int) = (17982175551994054210225300344147523313467254001 : Int) * 6580336687448202605566809 * 6580336687448202605566809 := rfl
  have hBridge15 : (q11EdgeS003G025082P04LogP1 * (q11EdgeS003G025082P04LogY ^ 2)) = N3.frac (17982175551994054210225300344147523313467254001) (43300830920176784066441412960080442565996162442481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43300830920176784066441412960080442565996162442481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43300830920176784066441412960080442565996162442481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17982175551994054210225300344147523313467254001 : Int) * 43300830920176784066441412960080442565996162442481 = (17982175551994054210225300344147523313467254001 : Int) * 43300830920176784066441412960080442565996162442481 := rfl
  have hBridge19 : (q11EdgeS003G025082P04LogP1 * (q11EdgeS003G025082P04LogY ^ 2)) = q11EdgeS003G025082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P04LogY ^ 2) 1 q11EdgeS003G025082P04LogP1 q11EdgeS003G025082P04LogP2 q11EdgeS003G025082P04LogP1_exact hBridge19
theorem q11EdgeS003G025082P04LogP3_exact : (q11EdgeS003G025082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P04LogP3 := by
  have hBridge1 : q11EdgeS003G025082P04LogP3 = N3.frac (2411367202909237782844884582719869261341376842224670248317766394381001) (284934046301030805959712557589470619856725372627591851597559865700865213129) := rfl
  have hBridge2 : q11EdgeS003G025082P04LogP2 = N3.frac (17982175551994054210225300344147523313467254001) (43300830920176784066441412960080442565996162442481) := rfl
  have hBridge3 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt4 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge8 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge10 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge9.trans hBridge8
  have hInt11 : (43300830920176784066441412960080442565996162442481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (284934046301030805959712557589470619856725372627591851597559865700865213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17982175551994054210225300344147523313467254001 : Int) * (134097634401185669127001 : Int) * (284934046301030805959712557589470619856725372627591851597559865700865213129 : Int) = (2411367202909237782844884582719869261341376842224670248317766394381001 : Int) * 43300830920176784066441412960080442565996162442481 * 6580336687448202605566809 := rfl
  have hBridge15 : (q11EdgeS003G025082P04LogP2 * (q11EdgeS003G025082P04LogY ^ 2)) = N3.frac (2411367202909237782844884582719869261341376842224670248317766394381001) (284934046301030805959712557589470619856725372627591851597559865700865213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (284934046301030805959712557589470619856725372627591851597559865700865213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (284934046301030805959712557589470619856725372627591851597559865700865213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2411367202909237782844884582719869261341376842224670248317766394381001 : Int) * 284934046301030805959712557589470619856725372627591851597559865700865213129 = (2411367202909237782844884582719869261341376842224670248317766394381001 : Int) * 284934046301030805959712557589470619856725372627591851597559865700865213129 := rfl
  have hBridge19 : (q11EdgeS003G025082P04LogP2 * (q11EdgeS003G025082P04LogY ^ 2)) = q11EdgeS003G025082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P04LogY ^ 2) 2 q11EdgeS003G025082P04LogP2 q11EdgeS003G025082P04LogP3 q11EdgeS003G025082P04LogP2_exact hBridge19
theorem q11EdgeS003G025082P04LogP4_exact : (q11EdgeS003G025082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P04LogP4 := by
  have hBridge1 : q11EdgeS003G025082P04LogP4 = N3.frac (323358637582732668232952163873189604940546076938501798618232935866337710373698376927450508001) (1874961958377737840340690589946827468209872620630567540881335758446668782857572012819339711633435361) := rfl
  have hBridge2 : q11EdgeS003G025082P04LogP3 = N3.frac (2411367202909237782844884582719869261341376842224670248317766394381001) (284934046301030805959712557589470619856725372627591851597559865700865213129) := rfl
  have hBridge3 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt4 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge8 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge10 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge9.trans hBridge8
  have hInt11 : (284934046301030805959712557589470619856725372627591851597559865700865213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1874961958377737840340690589946827468209872620630567540881335758446668782857572012819339711633435361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2411367202909237782844884582719869261341376842224670248317766394381001 : Int) * (134097634401185669127001 : Int) * (1874961958377737840340690589946827468209872620630567540881335758446668782857572012819339711633435361 : Int) = (323358637582732668232952163873189604940546076938501798618232935866337710373698376927450508001 : Int) * 284934046301030805959712557589470619856725372627591851597559865700865213129 * 6580336687448202605566809 := rfl
  have hBridge15 : (q11EdgeS003G025082P04LogP3 * (q11EdgeS003G025082P04LogY ^ 2)) = N3.frac (323358637582732668232952163873189604940546076938501798618232935866337710373698376927450508001) (1874961958377737840340690589946827468209872620630567540881335758446668782857572012819339711633435361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1874961958377737840340690589946827468209872620630567540881335758446668782857572012819339711633435361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1874961958377737840340690589946827468209872620630567540881335758446668782857572012819339711633435361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (323358637582732668232952163873189604940546076938501798618232935866337710373698376927450508001 : Int) * 1874961958377737840340690589946827468209872620630567540881335758446668782857572012819339711633435361 = (323358637582732668232952163873189604940546076938501798618232935866337710373698376927450508001 : Int) * 1874961958377737840340690589946827468209872620630567540881335758446668782857572012819339711633435361 := rfl
  have hBridge19 : (q11EdgeS003G025082P04LogP3 * (q11EdgeS003G025082P04LogY ^ 2)) = q11EdgeS003G025082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P04LogY ^ 2) 3 q11EdgeS003G025082P04LogP3 q11EdgeS003G025082P04LogP4 q11EdgeS003G025082P04LogP3_exact hBridge19
theorem q11EdgeS003G025082P04LogP5_exact : (q11EdgeS003G025082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P04LogP5 := by
  have hBridge1 : q11EdgeS003G025082P04LogP5 = N3.frac (43361628363034781451169864695411595362638300171412690818402114214175350105775198179772481682055633718934179635635001) (12337880962282758149945543854656680985779572396466547588606192809550034764870174553657876413840934389979560663510551268533049) := rfl
  have hBridge2 : q11EdgeS003G025082P04LogP4 = N3.frac (323358637582732668232952163873189604940546076938501798618232935866337710373698376927450508001) (1874961958377737840340690589946827468209872620630567540881335758446668782857572012819339711633435361) := rfl
  have hBridge3 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt4 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge8 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge10 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge9.trans hBridge8
  have hInt11 : (1874961958377737840340690589946827468209872620630567540881335758446668782857572012819339711633435361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12337880962282758149945543854656680985779572396466547588606192809550034764870174553657876413840934389979560663510551268533049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (323358637582732668232952163873189604940546076938501798618232935866337710373698376927450508001 : Int) * (134097634401185669127001 : Int) * (12337880962282758149945543854656680985779572396466547588606192809550034764870174553657876413840934389979560663510551268533049 : Int) = (43361628363034781451169864695411595362638300171412690818402114214175350105775198179772481682055633718934179635635001 : Int) * 1874961958377737840340690589946827468209872620630567540881335758446668782857572012819339711633435361 * 6580336687448202605566809 := rfl
  have hBridge15 : (q11EdgeS003G025082P04LogP4 * (q11EdgeS003G025082P04LogY ^ 2)) = N3.frac (43361628363034781451169864695411595362638300171412690818402114214175350105775198179772481682055633718934179635635001) (12337880962282758149945543854656680985779572396466547588606192809550034764870174553657876413840934389979560663510551268533049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12337880962282758149945543854656680985779572396466547588606192809550034764870174553657876413840934389979560663510551268533049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12337880962282758149945543854656680985779572396466547588606192809550034764870174553657876413840934389979560663510551268533049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43361628363034781451169864695411595362638300171412690818402114214175350105775198179772481682055633718934179635635001 : Int) * 12337880962282758149945543854656680985779572396466547588606192809550034764870174553657876413840934389979560663510551268533049 = (43361628363034781451169864695411595362638300171412690818402114214175350105775198179772481682055633718934179635635001 : Int) * 12337880962282758149945543854656680985779572396466547588606192809550034764870174553657876413840934389979560663510551268533049 := rfl
  have hBridge19 : (q11EdgeS003G025082P04LogP4 * (q11EdgeS003G025082P04LogY ^ 2)) = q11EdgeS003G025082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P04LogY ^ 2) 4 q11EdgeS003G025082P04LogP4 q11EdgeS003G025082P04LogP5 q11EdgeS003G025082P04LogP4_exact hBridge19
theorem q11EdgeS003G025082P04LogP6_exact : (q11EdgeS003G025082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P04LogP6 := by
  have hBridge1 : q11EdgeS003G025082P04LogP6 = N3.frac (5814691787266321141569419218244978873843374152867548358262688977859076558962337834597723736015162013514714145721950083714397863905949762001) (81187410741477967116103170198705854908391995100835803262287846815116269033923510407172394589304966404778300335716233890713293330334982144358593970641) := rfl
  have hBridge2 : q11EdgeS003G025082P04LogP5 = N3.frac (43361628363034781451169864695411595362638300171412690818402114214175350105775198179772481682055633718934179635635001) (12337880962282758149945543854656680985779572396466547588606192809550034764870174553657876413840934389979560663510551268533049) := rfl
  have hBridge3 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hInt4 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge8 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge10 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge9.trans hBridge8
  have hInt11 : (12337880962282758149945543854656680985779572396466547588606192809550034764870174553657876413840934389979560663510551268533049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81187410741477967116103170198705854908391995100835803262287846815116269033923510407172394589304966404778300335716233890713293330334982144358593970641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43361628363034781451169864695411595362638300171412690818402114214175350105775198179772481682055633718934179635635001 : Int) * (134097634401185669127001 : Int) * (81187410741477967116103170198705854908391995100835803262287846815116269033923510407172394589304966404778300335716233890713293330334982144358593970641 : Int) = (5814691787266321141569419218244978873843374152867548358262688977859076558962337834597723736015162013514714145721950083714397863905949762001 : Int) * 12337880962282758149945543854656680985779572396466547588606192809550034764870174553657876413840934389979560663510551268533049 * 6580336687448202605566809 := rfl
  have hBridge15 : (q11EdgeS003G025082P04LogP5 * (q11EdgeS003G025082P04LogY ^ 2)) = N3.frac (5814691787266321141569419218244978873843374152867548358262688977859076558962337834597723736015162013514714145721950083714397863905949762001) (81187410741477967116103170198705854908391995100835803262287846815116269033923510407172394589304966404778300335716233890713293330334982144358593970641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81187410741477967116103170198705854908391995100835803262287846815116269033923510407172394589304966404778300335716233890713293330334982144358593970641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81187410741477967116103170198705854908391995100835803262287846815116269033923510407172394589304966404778300335716233890713293330334982144358593970641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5814691787266321141569419218244978873843374152867548358262688977859076558962337834597723736015162013514714145721950083714397863905949762001 : Int) * 81187410741477967116103170198705854908391995100835803262287846815116269033923510407172394589304966404778300335716233890713293330334982144358593970641 = (5814691787266321141569419218244978873843374152867548358262688977859076558962337834597723736015162013514714145721950083714397863905949762001 : Int) * 81187410741477967116103170198705854908391995100835803262287846815116269033923510407172394589304966404778300335716233890713293330334982144358593970641 := rfl
  have hBridge19 : (q11EdgeS003G025082P04LogP5 * (q11EdgeS003G025082P04LogY ^ 2)) = q11EdgeS003G025082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P04LogY ^ 2) 5 q11EdgeS003G025082P04LogP5 q11EdgeS003G025082P04LogP6 q11EdgeS003G025082P04LogP5_exact hBridge19
def q11EdgeS003G025082P04LogPositive : QI := ⟨((1078200315801 : Rat) / 1099511627776), ((1078200315849 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P04LogPositive_exact : logPos q11EdgeS003G025082P04LogArgument q11EdgeS003G025082P04LogK = q11EdgeS003G025082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082P04LogArgument q11EdgeS003G025082P04LogK q11EdgeS003G025082P04LogDown q11EdgeS003G025082P04LogUp q11EdgeS003G025082P04LogY q11EdgeS003G025082P04LogH0 q11EdgeS003G025082P04LogP6 q11EdgeS003G025082P04LogPositive
    q11EdgeS003G025082P04LogDown_exact q11EdgeS003G025082P04LogUp_exact q11EdgeS003G025082P04LogY_exact q11EdgeS003G025082P04LogH0_exact q11EdgeS003G025082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P04LogDown = N3.frac (1465705066277) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082P04LogUp = N3.frac (732852533139) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G025082P04LogY = N3.frac (366193438501) (2565216694053) := rfl
  have hBridge7 : q11EdgeS003G025082P04LogH0 = N3.frac (434795556539441766575390289507862066181194128633193133388920875497035224803605290940974334852757069170991243881841444312710788) (431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715) := rfl
  have hBridge8 : q11EdgeS003G025082P04LogP6 = N3.frac (5814691787266321141569419218244978873843374152867548358262688977859076558962337834597723736015162013514714145721950083714397863905949762001) (81187410741477967116103170198705854908391995100835803262287846815116269033923510407172394589304966404778300335716233890713293330334982144358593970641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1465705066277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465705066276 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2565216694053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2565216694052 rfl
  have hInt15 : (0 : Int) * 2565216694053 ≤ (366193438501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366193438501 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G025082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366193438501 : Int) * (434795556539441766575390289507862066181194128633193133388920875497035224803605290940974334852757069170991243881841444312710788 : Int) * (1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895 : Int) = (159219279894134136929295981360969873088113904066381492878911286336078646401949743911271897510922476699760385119654597448559674158077248788 : Int) * 2565216694053 * 431825833679896535248094034912983834502285033876329165601216748334251216770456109378025674484432703649284623222869294398656715 := rfl
  have hBridge21 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogH0) = N3.frac (159219279894134136929295981360969873088113904066381492878911286336078646401949743911271897510922476699760385119654597448559674158077248788) (1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (159219279894134136929295981360969873088113904066381492878911286336078646401949743911271897510922476699760385119654597448559674158077248788 : Int) * (1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895 : Int) = (318438559788268273858591962721939746176227808132762985757822572672157292803899487822543795021844953399520770239309194897119348316154497576 : Int) * 1 * 1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogH0)) = N3.frac (318438559788268273858591962721939746176227808132762985757822572672157292803899487822543795021844953399520770239309194897119348316154497576) (1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (81187410741477967116103170198705854908391995100835803262287846815116269033923510407172394589304966404778300335716233890713293330334982144358593970641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (208263301380977132248709220677197024227080396838774991621664742856352240758017003474359309988020510591879620609578337541059272014901957355408337229507044561297973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366193438501 : Int) * (5814691787266321141569419218244978873843374152867548358262688977859076558962337834597723736015162013514714145721950083714397863905949762001 : Int) * (208263301380977132248709220677197024227080396838774991621664742856352240758017003474359309988020510591879620609578337541059272014901957355408337229507044561297973 : Int) = (2129301979402579345863817231118680168390807870354435542530111511416528302539025560208947056999056189599551805380025680226460155824489181819308780200501 : Int) * 2565216694053 * 81187410741477967116103170198705854908391995100835803262287846815116269033923510407172394589304966404778300335716233890713293330334982144358593970641 := rfl
  have hBridge31 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogP6) = N3.frac (2129301979402579345863817231118680168390807870354435542530111511416528302539025560208947056999056189599551805380025680226460155824489181819308780200501) (208263301380977132248709220677197024227080396838774991621664742856352240758017003474359309988020510591879620609578337541059272014901957355408337229507044561297973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2565216694053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (366193438501 : Int) * (366193438501 : Int) * (6580336687448202605566809 : Int) = (134097634401185669127001 : Int) * 2565216694053 * 2565216694053 := rfl
  have hBridge36 : (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) = N3.frac (134097634401185669127001) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G025082P04LogY ^ 2) = (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogY) := pow_two q11EdgeS003G025082P04LogY
  have hBridge38 : (q11EdgeS003G025082P04LogY ^ 2) = N3.frac (134097634401185669127001) (6580336687448202605566809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6580336687448202605566809 - (134097634401185669127001 : Int) * 1) * (6580336687448202605566809 : Int) = (6446239053047016936439808 : Int) * 1 * 6580336687448202605566809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G025082P04LogY ^ 2)) = N3.frac (6446239053047016936439808) (6580336687448202605566809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (208263301380977132248709220677197024227080396838774991621664742856352240758017003474359309988020510591879620609578337541059272014901957355408337229507044561297973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6580336687448202605566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (204019199996158735544866324964288340870726337837893982205892628694927644475155426471808546272886101565110778301201394133785554960297845449774967474131327701221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6446239053047016936439808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2129301979402579345863817231118680168390807870354435542530111511416528302539025560208947056999056189599551805380025680226460155824489181819308780200501 : Int) * 6580336687448202605566809 * (204019199996158735544866324964288340870726337837893982205892628694927644475155426471808546272886101565110778301201394133785554960297845449774967474131327701221376 : Int) = (2129301979402579345863817231118680168390807870354435542530111511416528302539025560208947056999056189599551805380025680226460155824489181819308780200501 : Int) * 208263301380977132248709220677197024227080396838774991621664742856352240758017003474359309988020510591879620609578337541059272014901957355408337229507044561297973 * (6446239053047016936439808 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogP6) / ((1 : Rat) - (q11EdgeS003G025082P04LogY ^ 2))) = N3.frac (2129301979402579345863817231118680168390807870354435542530111511416528302539025560208947056999056189599551805380025680226460155824489181819308780200501) (204019199996158735544866324964288340870726337837893982205892628694927644475155426471808546272886101565110778301201394133785554960297845449774967474131327701221376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (204019199996158735544866324964288340870726337837893982205892628694927644475155426471808546272886101565110778301201394133785554960297845449774967474131327701221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (102009599998079367772433162482144170435363168918946991102946314347463822237577713235904273136443050782555389150600697066892777480148922724887483737065663850610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2129301979402579345863817231118680168390807870354435542530111511416528302539025560208947056999056189599551805380025680226460155824489181819308780200501 : Int) * (102009599998079367772433162482144170435363168918946991102946314347463822237577713235904273136443050782555389150600697066892777480148922724887483737065663850610688 : Int) = (2129301979402579345863817231118680168390807870354435542530111511416528302539025560208947056999056189599551805380025680226460155824489181819308780200501 : Int) * 1 * 204019199996158735544866324964288340870726337837893982205892628694927644475155426471808546272886101565110778301201394133785554960297845449774967474131327701221376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogP6) / ((1 : Rat) - (q11EdgeS003G025082P04LogY ^ 2)))) = N3.frac (2129301979402579345863817231118680168390807870354435542530111511416528302539025560208947056999056189599551805380025680226460155824489181819308780200501) (102009599998079367772433162482144170435363168918946991102946314347463822237577713235904273136443050782555389150600697066892777480148922724887483737065663850610688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G025082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G025082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G025082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((732852533139 : Int) * 1099511627776 - (1465705066277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G025082P04LogUp - q11EdgeS003G025082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465705066277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1465705066277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1465705066277 : Int) = (1 : Int) * 1099511627776 * (1465705066277 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G025082P04LogUp - q11EdgeS003G025082P04LogDown) / q11EdgeS003G025082P04LogDown) = N3.frac (1) (1465705066277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (102009599998079367772433162482144170435363168918946991102946314347463822237577713235904273136443050782555389150600697066892777480148922724887483737065663850610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1190111999977592624011720228958348655079236970721048229534373667387077926105073321085549853258502259129812873423674799113749070601737431790353976932432744923791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((318438559788268273858591962721939746176227808132762985757822572672157292803899487822543795021844953399520770239309194897119348316154497576 : Int) * 102009599998079367772433162482144170435363168918946991102946314347463822237577713235904273136443050782555389150600697066892777480148922724887483737065663850610688 - (2129301979402579345863817231118680168390807870354435542530111511416528302539025560208947056999056189599551805380025680226460155824489181819308780200501 : Int) * 1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895) * (1190111999977592624011720228958348655079236970721048229534373667387077926105073321085549853258502259129812873423674799113749070601737431790353976932432744923791360 : Int) = (342121846659021870859253827427636591647735157667547673353803496145146963245159061061689718910150063272169751917697049543490999786625364586957567153920434965311723 : Int) * 1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895 * 102009599998079367772433162482144170435363168918946991102946314347463822237577713235904273136443050782555389150600697066892777480148922724887483737065663850610688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogP6) / ((1 : Rat) - (q11EdgeS003G025082P04LogY ^ 2))))) = N3.frac (342121846659021870859253827427636591647735157667547673353803496145146963245159061061689718910150063272169751917697049543490999786625364586957567153920434965311723) (1190111999977592624011720228958348655079236970721048229534373667387077926105073321085549853258502259129812873423674799113749070601737431790353976932432744923791360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G025082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1190111999977592624011720228958348655079236970721048229534373667387077926105073321085549853258502259129812873423674799113749070601737431790353976932432744923791360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (113497924802550566102191946883997788913654038498024771645963064898212235079295475109629617048120714104634559004180412207960993824170821360621831601374887936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((342121846659021870859253827427636591647735157667547673353803496145146963245159061061689718910150063272169751917697049543490999786625364586957567153920434965311723 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1190111999977592624011720228958348655079236970721048229534373667387077926105073321085549853258502259129812873423674799113749070601737431790353976932432744923791360) * (113497924802550566102191946883997788913654038498024771645963064898212235079295475109629617048120714104634559004180412207960993824170821360621831601374887936000000000000000000000 : Int) = (111298048400311269135486201286133759194490581679181477977963489269443788260220852709366710746232482731060008262009693562010012514569674420344335755163377050236182494283656040187 : Int) * 1190111999977592624011720228958348655079236970721048229534373667387077926105073321085549853258502259129812873423674799113749070601737431790353976932432744923791360 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogP6) / ((1 : Rat) - (q11EdgeS003G025082P04LogY ^ 2))))) + ((q11EdgeS003G025082P04LogK : Rat) * L2.lo)) = N3.frac (111298048400311269135486201286133759194490581679181477977963489269443788260220852709366710746232482731060008262009693562010012514569674420344335755163377050236182494283656040187) (113497924802550566102191946883997788913654038498024771645963064898212235079295475109629617048120714104634559004180412207960993824170821360621831601374887936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (102009599998079367772433162482144170435363168918946991102946314347463822237577713235904273136443050782555389150600697066892777480148922724887483737065663850610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3570335999932777872035160686875045965237710912163144688603121002161233778315219963256649559775506777389438620271024397341247211805212295371061930797298234771374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((318438559788268273858591962721939746176227808132762985757822572672157292803899487822543795021844953399520770239309194897119348316154497576 : Int) * 102009599998079367772433162482144170435363168918946991102946314347463822237577713235904273136443050782555389150600697066892777480148922724887483737065663850610688 + (2129301979402579345863817231118680168390807870354435542530111511416528302539025560208947056999056189599551805380025680226460155824489181819308780200501 : Int) * 1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895) * (3570335999932777872035160686875045965237710912163144688603121002161233778315219963256649559775506777389438620271024397341247211805212295371061930797298234771374080 : Int) = (1026365540126116751135942036493376981121513084789999570986220976412548695534634164362800945945076483806443189025059775007074796975728304668586944189112919509970239 : Int) * 1107726837479024813596204766408753953467782893274536213834777195316282400911102092259635590745111975268374569942216481602246969096329015895 * 102009599998079367772433162482144170435363168918946991102946314347463822237577713235904273136443050782555389150600697066892777480148922724887483737065663850610688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogP6) / ((1 : Rat) - (q11EdgeS003G025082P04LogY ^ 2))))) = N3.frac (1026365540126116751135942036493376981121513084789999570986220976412548695534634164362800945945076483806443189025059775007074796975728304668586944189112919509970239) (3570335999932777872035160686875045965237710912163144688603121002161233778315219963256649559775506777389438620271024397341247211805212295371061930797298234771374080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3570335999932777872035160686875045965237710912163144688603121002161233778315219963256649559775506777389438620271024397341247211805212295371061930797298234771374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465705066277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3570335999932777872035160686875045965237710912163144688603121002161233778315219963256649559775506777389438620271024397341247211805212295371061930797298234771374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1026365540126116751135942036493376981121513084789999570986220976412548695534634164362800945945076483806443189025059775007074796975728304668586944189112919509970239 : Int) * 1465705066277 + (1 : Int) * 3570335999932777872035160686875045965237710912163144688603121002161233778315219963256649559775506777389438620271024397341247211805212295371061930797298234771374080) * (3570335999932777872035160686875045965237710912163144688603121002161233778315219963256649559775506777389438620271024397341247211805212295371061930797298234771374080 : Int) = (1026365540128552668212357482847485497279692882600306045644137080803198567304915143454366280518937506323244671882345217362776497787624028911727478357138462764969279 : Int) * 3570335999932777872035160686875045965237710912163144688603121002161233778315219963256649559775506777389438620271024397341247211805212295371061930797298234771374080 * 1465705066277 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogP6) / ((1 : Rat) - (q11EdgeS003G025082P04LogY ^ 2))))) + ((q11EdgeS003G025082P04LogUp - q11EdgeS003G025082P04LogDown) / q11EdgeS003G025082P04LogDown)) = N3.frac (1026365540128552668212357482847485497279692882600306045644137080803198567304915143454366280518937506323244671882345217362776497787624028911727478357138462764969279) (3570335999932777872035160686875045965237710912163144688603121002161233778315219963256649559775506777389438620271024397341247211805212295371061930797298234771374080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G025082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3570335999932777872035160686875045965237710912163144688603121002161233778315219963256649559775506777389438620271024397341247211805212295371061930797298234771374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (340493774407651698306575840651993366740962115494074314937889194694636705237886425328888851144362142313903677012541236623882981472512464081865494804124663808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1026365540128552668212357482847485497279692882600306045644137080803198567304915143454366280518937506323244671882345217362776497787624028911727478357138462764969279 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3570335999932777872035160686875045965237710912163144688603121002161233778315219963256649559775506777389438620271024397341247211805212295371061930797298234771374080) * (340493774407651698306575840651993366740962115494074314937889194694636705237886425328888851144362142313903677012541236623882981472512464081865494804124663808000000000000000000000 : Int) = (333894145215380738829470987945440128387659764817182540427646218777256919271518831900478897112850827296839851607263743267444540359720352868824528729569260385442622259576479503119 : Int) * 3570335999932777872035160686875045965237710912163144688603121002161233778315219963256649559775506777389438620271024397341247211805212295371061930797298234771374080 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogP6) / ((1 : Rat) - (q11EdgeS003G025082P04LogY ^ 2))))) + ((q11EdgeS003G025082P04LogUp - q11EdgeS003G025082P04LogDown) / q11EdgeS003G025082P04LogDown)) + ((q11EdgeS003G025082P04LogK : Rat) * L2.hi)) = N3.frac (333894145215380738829470987945440128387659764817182540427646218777256919271518831900478897112850827296839851607263743267444540359720352868824528729569260385442622259576479503119) (340493774407651698306575840651993366740962115494074314937889194694636705237886425328888851144362142313903677012541236623882981472512464081865494804124663808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (113497924802550566102191946883997788913654038498024771645963064898212235079295475109629617048120714104634559004180412207960993824170821360621831601374887936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1078200315801 : Int) * 113497924802550566102191946883997788913654038498024771645963064898212235079295475109629617048120714104634559004180412207960993824170821360621831601374887936000000000000000000000 ≤ (111298048400311269135486201286133759194490581679181477977963489269443788260220852709366710746232482731060008262009693562010012514569674420344335755163377050236182494283656040187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50105450580178692658280389512825003748589759461846004108558905308877291941543777270581385766983242092598347654677226793843380087134518243717178940241262806018467818502841434112 rfl
  have hInt114 : (111298048400311269135486201286133759194490581679181477977963489269443788260220852709366710746232482731060008262009693562010012514569674420344335755163377050236182494283656040187 : Int) * 1099511627776 < ((1078200315801 : Int)+1) * 113497924802550566102191946883997788913654038498024771645963064898212235079295475109629617048120714104634559004180412207960993824170821360621831601374887936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63392474222371873443911557371172785165064279036178767537404159589334943137751697839048231281137472012036211349503185414117613737036303116904652661133625129981532181497158565887 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogP6) / ((1 : Rat) - (q11EdgeS003G025082P04LogY ^ 2))))) + ((q11EdgeS003G025082P04LogK : Rat) * L2.lo))) = N3.frac (1078200315801) 1099511627776 := root129_rdn_cert (1078200315801 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (340493774407651698306575840651993366740962115494074314937889194694636705237886425328888851144362142313903677012541236623882981472512464081865494804124663808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1078200315849 : Int)-1) * 340493774407651698306575840651993366740962115494074314937889194694636705237886425328888851144362142313903677012541236623882981472512464081865494804124663808000000000000000000000 < (333894145215380738829470987945440128387659764817182540427646218777256919271518831900478897112850827296839851607263743267444540359720352868824528729569260385442622259576479503119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31678039865496710512383169359963040288529141311866937849510177283475213174041215750721801671769064718309840339771674865382863774237160304759378777996345692826182837871359033343 rfl
  have hInt118 : (333894145215380738829470987945440128387659764817182540427646218777256919271518831900478897112850827296839851607263743267444540359720352868824528729569260385442622259576479503119 : Int) * 1099511627776 ≤ (1078200315849 : Int) * 340493774407651698306575840651993366740962115494074314937889194694636705237886425328888851144362142313903677012541236623882981472512464081865494804124663808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308815734542154987794192671292030326452432974182207377088379017411161492063845209578167049472593077595593836672769561758500117698275303777106116026128318115173817162128640966656 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogP6) / ((1 : Rat) - (q11EdgeS003G025082P04LogY ^ 2))))) + ((q11EdgeS003G025082P04LogUp - q11EdgeS003G025082P04LogDown) / q11EdgeS003G025082P04LogDown)) + ((q11EdgeS003G025082P04LogK : Rat) * L2.hi))) = N3.frac (1078200315849) 1099511627776 := root129_rup_cert (1078200315849 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G025082P04LogPositive.lo = N3.frac (1078200315801) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G025082P04LogPositive.hi = N3.frac (1078200315849) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1078200315801 : Int) * 1099511627776 = (1078200315801 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogP6) / ((1 : Rat) - (q11EdgeS003G025082P04LogY ^ 2))))) + ((q11EdgeS003G025082P04LogK : Rat) * L2.lo))) = q11EdgeS003G025082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1078200315849 : Int) * 1099511627776 = (1078200315849 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P04LogY * q11EdgeS003G025082P04LogP6) / ((1 : Rat) - (q11EdgeS003G025082P04LogY ^ 2))))) + ((q11EdgeS003G025082P04LogUp - q11EdgeS003G025082P04LogDown) / q11EdgeS003G025082P04LogDown)) + ((q11EdgeS003G025082P04LogK : Rat) * L2.hi))) = q11EdgeS003G025082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G025082P04LogValue : QI := ⟨((1078200315801 : Rat) / 1099511627776), ((1078200315849 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P04LogValue_exact : logI q11EdgeS003G025082P04LogArgument = q11EdgeS003G025082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082P04LogArgument q11EdgeS003G025082P04LogK q11EdgeS003G025082P04LogPositive q11EdgeS003G025082P04LogValue q11EdgeS003G025082P04LogK_exact q11EdgeS003G025082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P04LogArgument = N3.frac (70011368823881237113268249503391116990608521) (26259823981464991623302801929116738025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt7 : (0 : Int) * 26259823981464991623302801929116738025000000 < (70011368823881237113268249503391116990608521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70011368823881237113268249503391116990608520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P04LogPositive.lo = N3.frac (1078200315801) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G025082P04LogPositive.hi = N3.frac (1078200315849) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G025082P04LogValue.lo = N3.frac (1078200315801) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G025082P04LogValue.hi = N3.frac (1078200315849) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1078200315801 : Int) * 1099511627776 = (1078200315801 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G025082P04LogPositive.lo = q11EdgeS003G025082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1078200315849 : Int) * 1099511627776 = (1078200315849 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G025082P04LogPositive.hi = q11EdgeS003G025082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082P04AtanMagnitude : Rat := ((8169984499049138262211 : Rat) / 1806300669650000000000)
def q11EdgeS003G025082P04AtanReduced : Rat := ((1806300669650000000000 : Rat) / 8169984499049138262211)
def q11EdgeS003G025082P04AtanRatio : Rat := ((-944781820449138262211 : Rat) / 34486238665846553048844)
def q11EdgeS003G025082P04AtanDown : Rat := ((-15061059679 : Rat) / 549755813888)
def q11EdgeS003G025082P04AtanUp : Rat := ((-30122119357 : Rat) / 1099511627776)
def q11EdgeS003G025082P04AtanIndex : Nat := 1
theorem q11EdgeS003G025082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082P04AtanArgument = q11EdgeS003G025082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082P04AtanArgument = N3.frac (8169984499049138262211) (1806300669650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (0 : Int) * 1806300669650000000000 ≤ (8169984499049138262211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8169984499049138262211 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082P04AtanMagnitude = N3.frac (8169984499049138262211) (1806300669650000000000) := rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8169984499049138262211 : Int) * 1806300669650000000000 = (8169984499049138262211 : Int) * 1806300669650000000000 := rfl
  have hBridge11 : q11EdgeS003G025082P04AtanArgument = q11EdgeS003G025082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082P04AtanMagnitude = q11EdgeS003G025082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G025082P04AtanMagnitude = N3.frac (8169984499049138262211) (1806300669650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (1 : Int) * 1806300669650000000000 < (8169984499049138262211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6363683829399138262210 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8169984499049138262211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8169984499049138262211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1806300669650000000000 * (8169984499049138262211 : Int) = (1806300669650000000000 : Int) * 1 * (8169984499049138262211 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082P04AtanMagnitude) = N3.frac (1806300669650000000000) (8169984499049138262211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082P04AtanReduced = N3.frac (1806300669650000000000) (8169984499049138262211) := rfl
  have hInt14 : (8169984499049138262211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8169984499049138262211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1806300669650000000000 : Int) * 8169984499049138262211 = (1806300669650000000000 : Int) * 8169984499049138262211 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082P04AtanMagnitude) = q11EdgeS003G025082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082P04AtanIndex_exact : atIdx q11EdgeS003G025082P04AtanReduced = q11EdgeS003G025082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G025082P04AtanReduced = N3.frac (1806300669650000000000) (8169984499049138262211) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8169984499049138262211 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8169984499049138262210 rfl
  have hInt12 : (1 : Int) * 8169984499049138262211 ≤ (1806300669650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6280420858150861737789 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G025082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8169984499049138262211 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8169984499049138262210 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1806300669650000000000 : Int) * 8 < (3 : Int) * 8169984499049138262211 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10059548139947414786632 rfl
  have hBridge25 : q11EdgeS003G025082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G025082P04AtanIndex]
theorem q11EdgeS003G025082P04AtanRatio_exact : (q11EdgeS003G025082P04AtanReduced - (q11EdgeS003G025082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082P04AtanReduced * ((q11EdgeS003G025082P04AtanIndex : Rat) / 4)) = q11EdgeS003G025082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G025082P04AtanReduced = N3.frac (1806300669650000000000) (8169984499049138262211) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G025082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G025082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8169984499049138262211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32679937996196553048844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1806300669650000000000 : Int) * 4 - (1 : Int) * 8169984499049138262211) * (32679937996196553048844 : Int) = (-944781820449138262211 : Int) * 8169984499049138262211 * 4 := rfl
  have hBridge16 : (q11EdgeS003G025082P04AtanReduced - ((q11EdgeS003G025082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-944781820449138262211) (32679937996196553048844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8169984499049138262211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8169984499049138262211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806300669650000000000 : Int) * (1 : Int) * (8169984499049138262211 : Int) = (451575167412500000000 : Int) * 8169984499049138262211 * 4 := rfl
  have hBridge22 : (q11EdgeS003G025082P04AtanReduced * ((q11EdgeS003G025082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (451575167412500000000) (8169984499049138262211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8169984499049138262211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8169984499049138262211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8169984499049138262211 + (451575167412500000000 : Int) * 1) * (8169984499049138262211 : Int) = (8621559666461638262211 : Int) * 1 * 8169984499049138262211 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082P04AtanReduced * ((q11EdgeS003G025082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8621559666461638262211) (8169984499049138262211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32679937996196553048844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8169984499049138262211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34486238665846553048844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8621559666461638262211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-944781820449138262211 : Int) * 8169984499049138262211 * (34486238665846553048844 : Int) = (-944781820449138262211 : Int) * 32679937996196553048844 * (8621559666461638262211 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082P04AtanReduced - ((q11EdgeS003G025082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P04AtanReduced * ((q11EdgeS003G025082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-944781820449138262211) (34486238665846553048844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082P04AtanRatio = N3.frac (-944781820449138262211) (34486238665846553048844) := rfl
  have hInt35 : (34486238665846553048844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34486238665846553048844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-944781820449138262211 : Int) * 34486238665846553048844 = (-944781820449138262211 : Int) * 34486238665846553048844 := rfl
  have hBridge38 : ((q11EdgeS003G025082P04AtanReduced - ((q11EdgeS003G025082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P04AtanReduced * ((q11EdgeS003G025082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082P04AtanDown_exact : rdn q11EdgeS003G025082P04AtanRatio = q11EdgeS003G025082P04AtanDown := by
  have hBridge1 : q11EdgeS003G025082P04AtanRatio = N3.frac (-944781820449138262211) (34486238665846553048844) := rfl
  have hInt2 : 0 < (34486238665846553048844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-30122119358 : Int) * 34486238665846553048844 ≤ (-944781820449138262211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5899974950057253149416 rfl
  have hInt4 : (-944781820449138262211 : Int) * 1099511627776 < ((-30122119358 : Int)+1) * 34486238665846553048844 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28586263715789299899427 rfl
  have hBridge5 : (rdn q11EdgeS003G025082P04AtanRatio) = N3.frac (-30122119358) 1099511627776 := root129_rdn_cert (-30122119358 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-30122119358 : Int) * 549755813888 = (-15061059679 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082P04AtanRatio) = q11EdgeS003G025082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082P04AtanUp_exact : rup q11EdgeS003G025082P04AtanRatio = q11EdgeS003G025082P04AtanUp := by
  have hBridge1 : q11EdgeS003G025082P04AtanRatio = N3.frac (-944781820449138262211) (34486238665846553048844) := rfl
  have hInt2 : 0 < (34486238665846553048844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-30122119357 : Int)-1) * 34486238665846553048844 < (-944781820449138262211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5899974950057253149415 rfl
  have hInt4 : (-944781820449138262211 : Int) * 1099511627776 ≤ (-30122119357 : Int) * 34486238665846553048844 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28586263715789299899428 rfl
  have hBridge5 : (rup q11EdgeS003G025082P04AtanRatio) = N3.frac (-30122119357) 1099511627776 := root129_rup_cert (-30122119357 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P04AtanUp = N3.frac (-30122119357) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-30122119357 : Int) * 1099511627776 = (-30122119357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082P04AtanRatio) = q11EdgeS003G025082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082P04AtanH0 : Rat := ((8735603870276994541484027637283085851248073662174012228309147950369669864876099841095327794770504602804168837104417943557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G025082P04AtanH1 : Rat := ((9632635349203011826692180338853246070611288148039612416431925396256051642013157722916726387892283 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G025082P04AtanH2 : Rat := ((19121390441900192989796027007785141929799875727204362277703712389865430917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G025082P04AtanH3 : Rat := ((9037765746789511412855372307214509651181149940159 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G025082P04AtanH4 : Rat := ((3322504484272340634194615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G025082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P04AtanP1 : Rat := ((226835518654399583041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G025082P04AtanP2 : Rat := ((51454352523210461224417314760234654807681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G025082P04AtanP3 : Rat := ((11671674741628758831693167941754862832129923007223012444137921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G025082P04AtanP4 : Rat := ((2647550393582814757596225751803313536677908539823519763152643548221887807096597761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G025082P04AtanP5 : Rat := ((600558466692017535078013722729355679624140515031706142834411689062382913253942987067970613608094171201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G025082P04AtanP6 : Rat := ((136227991274374754229502974724534540954350500268626581968369256479397961671267141685293578633035914988337263334596870202241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G025082P04AtanH6_exact : hsum (-q11EdgeS003G025082P04AtanDown ^ 2) 6 0 = q11EdgeS003G025082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge8 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (-226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082P04AtanH5_exact : hsum (-q11EdgeS003G025082P04AtanDown ^ 2) 5 1 = q11EdgeS003G025082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge8 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (-226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-226835518654399583041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH6)) = q11EdgeS003G025082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P04AtanDown ^ 2) 5 0 q11EdgeS003G025082P04AtanH6 q11EdgeS003G025082P04AtanH5 q11EdgeS003G025082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3c350a1e34f3f56c : q11EdgeS003G025082P04AtanH4 = N3.frac (3322504484272340634194615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanH4_exact : hsum (-q11EdgeS003G025082P04AtanDown ^ 2) 4 2 = q11EdgeS003G025082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge8 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (-226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P04AtanH4 = N3.frac (3322504484272340634194615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3c350a1e34f3f56c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-226835518654399583041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-226835518654399583041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH5) = N3.frac (-226835518654399583041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-226835518654399583041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322504484272340634194615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH5)) = N3.frac (3322504484272340634194615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322504484272340634194615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322504484272340634194615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH5)) = q11EdgeS003G025082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P04AtanDown ^ 2) 4 1 q11EdgeS003G025082P04AtanH5 q11EdgeS003G025082P04AtanH4 q11EdgeS003G025082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e50832ac7567be50 : q11EdgeS003G025082P04AtanH3 = N3.frac (9037765746789511412855372307214509651181149940159) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanH3_exact : hsum (-q11EdgeS003G025082P04AtanDown ^ 2) 3 3 = q11EdgeS003G025082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge8 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (-226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P04AtanH3 = N3.frac (9037765746789511412855372307214509651181149940159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e50832ac7567be50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P04AtanH4 = N3.frac (3322504484272340634194615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3c350a1e34f3f56c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-226835518654399583041 : Int) * (3322504484272340634194615 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-753662027921484789989656459641647562847524215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH4) = N3.frac (-753662027921484789989656459641647562847524215) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-753662027921484789989656459641647562847524215 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037765746789511412855372307214509651181149940159 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH4)) = N3.frac (9037765746789511412855372307214509651181149940159) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037765746789511412855372307214509651181149940159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037765746789511412855372307214509651181149940159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH4)) = q11EdgeS003G025082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P04AtanDown ^ 2) 3 2 q11EdgeS003G025082P04AtanH4 q11EdgeS003G025082P04AtanH3 q11EdgeS003G025082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d7843ebca035be3e : q11EdgeS003G025082P04AtanH2 = N3.frac (19121390441900192989796027007785141929799875727204362277703712389865430917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanH2_exact : hsum (-q11EdgeS003G025082P04AtanDown ^ 2) 2 4 = q11EdgeS003G025082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge8 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (-226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P04AtanH2 = N3.frac (19121390441900192989796027007785141929799875727204362277703712389865430917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7843ebca035be3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P04AtanH3 = N3.frac (9037765746789511412855372307214509651181149940159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e50832ac7567be50
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-226835518654399583041 : Int) * (9037765746789511412855372307214509651181149940159 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2050086280649965794623248489354524878919668730389850641360951701243519 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH3) = N3.frac (-2050086280649965794623248489354524878919668730389850641360951701243519) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2050086280649965794623248489354524878919668730389850641360951701243519 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19121390441900192989796027007785141929799875727204362277703712389865430917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH3)) = N3.frac (19121390441900192989796027007785141929799875727204362277703712389865430917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19121390441900192989796027007785141929799875727204362277703712389865430917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19121390441900192989796027007785141929799875727204362277703712389865430917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH3)) = q11EdgeS003G025082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P04AtanDown ^ 2) 2 3 q11EdgeS003G025082P04AtanH3 q11EdgeS003G025082P04AtanH2 q11EdgeS003G025082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7f39991341e7164a : q11EdgeS003G025082P04AtanH1 = N3.frac (9632635349203011826692180338853246070611288148039612416431925396256051642013157722916726387892283) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanH1_exact : hsum (-q11EdgeS003G025082P04AtanDown ^ 2) 1 5 = q11EdgeS003G025082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge8 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (-226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P04AtanH1 = N3.frac (9632635349203011826692180338853246070611288148039612416431925396256051642013157722916726387892283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7f39991341e7164a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P04AtanH2 = N3.frac (19121390441900192989796027007785141929799875727204362277703712389865430917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7843ebca035be3e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-226835518654399583041 : Int) * (19121390441900192989796027007785141929799875727204362277703712389865430917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4337410518281709113483999528912883943882646186692072977578732785603761411216633632184590278597 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH2) = N3.frac (-4337410518281709113483999528912883943882646186692072977578732785603761411216633632184590278597) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4337410518281709113483999528912883943882646186692072977578732785603761411216633632184590278597 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632635349203011826692180338853246070611288148039612416431925396256051642013157722916726387892283 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH2)) = N3.frac (9632635349203011826692180338853246070611288148039612416431925396256051642013157722916726387892283) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632635349203011826692180338853246070611288148039612416431925396256051642013157722916726387892283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632635349203011826692180338853246070611288148039612416431925396256051642013157722916726387892283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH2)) = q11EdgeS003G025082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P04AtanDown ^ 2) 1 4 q11EdgeS003G025082P04AtanH2 q11EdgeS003G025082P04AtanH1 q11EdgeS003G025082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_de6414a6f55f83ac : q11EdgeS003G025082P04AtanH0 = N3.frac (8735603870276994541484027637283085851248073662174012228309147950369669864876099841095327794770504602804168837104417943557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanH0_exact : hsum (-q11EdgeS003G025082P04AtanDown ^ 2) 0 6 = q11EdgeS003G025082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge8 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (-226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P04AtanH0 = N3.frac (8735603870276994541484027637283085851248073662174012228309147950369669864876099841095327794770504602804168837104417943557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_de6414a6f55f83ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P04AtanH1 = N3.frac (9632635349203011826692180338853246070611288148039612416431925396256051642013157722916726387892283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7f39991341e7164a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-226835518654399583041 : Int) * (9632635349203011826692180338853246070611288148039612416431925396256051642013157722916726387892283 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2185023835445168630972295324761946166409318444405224775065594955861395171121584091899889912774289701108986026021572603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH1) = N3.frac (-2185023835445168630972295324761946166409318444405224775065594955861395171121584091899889912774289701108986026021572603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2185023835445168630972295324761946166409318444405224775065594955861395171121584091899889912774289701108986026021572603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735603870276994541484027637283085851248073662174012228309147950369669864876099841095327794770504602804168837104417943557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH1)) = N3.frac (8735603870276994541484027637283085851248073662174012228309147950369669864876099841095327794770504602804168837104417943557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735603870276994541484027637283085851248073662174012228309147950369669864876099841095327794770504602804168837104417943557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735603870276994541484027637283085851248073662174012228309147950369669864876099841095327794770504602804168837104417943557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P04AtanDown ^ 2)) * q11EdgeS003G025082P04AtanH1)) = q11EdgeS003G025082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P04AtanDown ^ 2) 0 5 q11EdgeS003G025082P04AtanH1 q11EdgeS003G025082P04AtanH0 q11EdgeS003G025082P04AtanH1_exact hBridge33
theorem q11EdgeS003G025082P04AtanP0_exact : (q11EdgeS003G025082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G025082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e3353342bbaed7fe : q11EdgeS003G025082P04AtanP1 = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanP1_exact : (q11EdgeS003G025082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G025082P04AtanP1 = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e3353342bbaed7fe
  have hBridge2 : q11EdgeS003G025082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge10 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (226835518654399583041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P04AtanP0 * (q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226835518654399583041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (226835518654399583041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P04AtanP0 * (q11EdgeS003G025082P04AtanDown ^ 2)) = q11EdgeS003G025082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P04AtanDown ^ 2) 0 q11EdgeS003G025082P04AtanP0 q11EdgeS003G025082P04AtanP1 q11EdgeS003G025082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cf7383557b36962b : q11EdgeS003G025082P04AtanP2 = N3.frac (51454352523210461224417314760234654807681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanP2_exact : (q11EdgeS003G025082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G025082P04AtanP2 = N3.frac (51454352523210461224417314760234654807681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cf7383557b36962b
  have hBridge2 : q11EdgeS003G025082P04AtanP1 = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e3353342bbaed7fe
  have hBridge3 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge10 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226835518654399583041 : Int) * (226835518654399583041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (51454352523210461224417314760234654807681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P04AtanP1 * (q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (51454352523210461224417314760234654807681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51454352523210461224417314760234654807681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (51454352523210461224417314760234654807681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P04AtanP1 * (q11EdgeS003G025082P04AtanDown ^ 2)) = q11EdgeS003G025082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P04AtanDown ^ 2) 1 q11EdgeS003G025082P04AtanP1 q11EdgeS003G025082P04AtanP2 q11EdgeS003G025082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4e4069d2ffebafa7 : q11EdgeS003G025082P04AtanP3 = N3.frac (11671674741628758831693167941754862832129923007223012444137921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanP3_exact : (q11EdgeS003G025082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G025082P04AtanP3 = N3.frac (11671674741628758831693167941754862832129923007223012444137921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e4069d2ffebafa7
  have hBridge2 : q11EdgeS003G025082P04AtanP2 = N3.frac (51454352523210461224417314760234654807681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cf7383557b36962b
  have hBridge3 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge10 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51454352523210461224417314760234654807681 : Int) * (226835518654399583041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11671674741628758831693167941754862832129923007223012444137921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P04AtanP2 * (q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (11671674741628758831693167941754862832129923007223012444137921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11671674741628758831693167941754862832129923007223012444137921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11671674741628758831693167941754862832129923007223012444137921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P04AtanP2 * (q11EdgeS003G025082P04AtanDown ^ 2)) = q11EdgeS003G025082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P04AtanDown ^ 2) 2 q11EdgeS003G025082P04AtanP2 q11EdgeS003G025082P04AtanP3 q11EdgeS003G025082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fbb8a2a24a832859 : q11EdgeS003G025082P04AtanP4 = N3.frac (2647550393582814757596225751803313536677908539823519763152643548221887807096597761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanP4_exact : (q11EdgeS003G025082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G025082P04AtanP4 = N3.frac (2647550393582814757596225751803313536677908539823519763152643548221887807096597761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fbb8a2a24a832859
  have hBridge2 : q11EdgeS003G025082P04AtanP3 = N3.frac (11671674741628758831693167941754862832129923007223012444137921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e4069d2ffebafa7
  have hBridge3 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge10 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11671674741628758831693167941754862832129923007223012444137921 : Int) * (226835518654399583041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2647550393582814757596225751803313536677908539823519763152643548221887807096597761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P04AtanP3 * (q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (2647550393582814757596225751803313536677908539823519763152643548221887807096597761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2647550393582814757596225751803313536677908539823519763152643548221887807096597761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2647550393582814757596225751803313536677908539823519763152643548221887807096597761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P04AtanP3 * (q11EdgeS003G025082P04AtanDown ^ 2)) = q11EdgeS003G025082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P04AtanDown ^ 2) 3 q11EdgeS003G025082P04AtanP3 q11EdgeS003G025082P04AtanP4 q11EdgeS003G025082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_30d7cb52202c9242 : q11EdgeS003G025082P04AtanP5 = N3.frac (600558466692017535078013722729355679624140515031706142834411689062382913253942987067970613608094171201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanP5_exact : (q11EdgeS003G025082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G025082P04AtanP5 = N3.frac (600558466692017535078013722729355679624140515031706142834411689062382913253942987067970613608094171201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_30d7cb52202c9242
  have hBridge2 : q11EdgeS003G025082P04AtanP4 = N3.frac (2647550393582814757596225751803313536677908539823519763152643548221887807096597761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fbb8a2a24a832859
  have hBridge3 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge10 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2647550393582814757596225751803313536677908539823519763152643548221887807096597761 : Int) * (226835518654399583041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (600558466692017535078013722729355679624140515031706142834411689062382913253942987067970613608094171201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P04AtanP4 * (q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (600558466692017535078013722729355679624140515031706142834411689062382913253942987067970613608094171201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (600558466692017535078013722729355679624140515031706142834411689062382913253942987067970613608094171201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (600558466692017535078013722729355679624140515031706142834411689062382913253942987067970613608094171201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P04AtanP4 * (q11EdgeS003G025082P04AtanDown ^ 2)) = q11EdgeS003G025082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P04AtanDown ^ 2) 4 q11EdgeS003G025082P04AtanP4 q11EdgeS003G025082P04AtanP5 q11EdgeS003G025082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9c0c687054c7689e : q11EdgeS003G025082P04AtanP6 = N3.frac (136227991274374754229502974724534540954350500268626581968369256479397961671267141685293578633035914988337263334596870202241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanP6_exact : (q11EdgeS003G025082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G025082P04AtanP6 = N3.frac (136227991274374754229502974724534540954350500268626581968369256479397961671267141685293578633035914988337263334596870202241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9c0c687054c7689e
  have hBridge2 : q11EdgeS003G025082P04AtanP5 = N3.frac (600558466692017535078013722729355679624140515031706142834411689062382913253942987067970613608094171201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_30d7cb52202c9242
  have hBridge3 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-15061059679 : Int) * (-15061059679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (226835518654399583041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P04AtanDown ^ 2) = (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanDown) := pow_two q11EdgeS003G025082P04AtanDown
  have hBridge10 : (q11EdgeS003G025082P04AtanDown ^ 2) = N3.frac (226835518654399583041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (600558466692017535078013722729355679624140515031706142834411689062382913253942987067970613608094171201 : Int) * (226835518654399583041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (136227991274374754229502974724534540954350500268626581968369256479397961671267141685293578633035914988337263334596870202241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P04AtanP5 * (q11EdgeS003G025082P04AtanDown ^ 2)) = N3.frac (136227991274374754229502974724534540954350500268626581968369256479397961671267141685293578633035914988337263334596870202241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136227991274374754229502974724534540954350500268626581968369256479397961671267141685293578633035914988337263334596870202241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (136227991274374754229502974724534540954350500268626581968369256479397961671267141685293578633035914988337263334596870202241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P04AtanP5 * (q11EdgeS003G025082P04AtanDown ^ 2)) = q11EdgeS003G025082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P04AtanDown ^ 2) 5 q11EdgeS003G025082P04AtanP5 q11EdgeS003G025082P04AtanP6 q11EdgeS003G025082P04AtanP5_exact hBridge19
def q11EdgeS003G025082P04AtanSeries : QI := ⟨((-516929688611639558899188637160306512104263185747998451761621062855634809743500965786504518537620666636007608193149436016085952785948772385071443147094449751 : Rat) / (45045 * 2 ^ 507)), ((-516929688594474133659264054642029292305637052297414235081906880364973540903858084423452421962210826958463455440881758051421676810335688193585363163491639721 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G025082P04AtanShifted : QI := ⟨((391645035056720772679166775723899248525499831123718593014777819809331863492879450749549974727208213841025180214201084304315588724101446673292969712457855407841128084158297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((391645035058357795200917392921035530272890638342589291262256632463583705163951957219284169041337687756189334218043026926589307442760249249503972916975870159056330318661799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G025082P04AtanPositive : QI := ⟨((2435671002351370833946173504035189867301503015701835337386154296085319756040235256233914799183746217454586645518023024637159376085039078803120999248382399389708918672078681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2435671002353007856476923747693061116732899201942532158913149627353097589742696609119413785176284417280683227580264646993250336666889162104344831513026720752867918729169063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G025082P04AtanValue : QI := ⟨((1487866524353 : Rat) / 1099511627776), ((1487866524355 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fb7d841afd295ce1 : q11EdgeS003G025082P04AtanSeries.lo = N3.frac (-516929688611639558899188637160306512104263185747998451761621062855634809743500965786504518537620666636007608193149436016085952785948772385071443147094449751) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9947925514e0bd3b : q11EdgeS003G025082P04AtanSeries.hi = N3.frac (-516929688594474133659264054642029292305637052297414235081906880364973540903858084423452421962210826958463455440881758051421676810335688193585363163491639721) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanSeries_exact : atser q11EdgeS003G025082P04AtanRatio = q11EdgeS003G025082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082P04AtanRatio q11EdgeS003G025082P04AtanDown q11EdgeS003G025082P04AtanUp q11EdgeS003G025082P04AtanH0 q11EdgeS003G025082P04AtanP6 q11EdgeS003G025082P04AtanSeries
    q11EdgeS003G025082P04AtanDown_exact q11EdgeS003G025082P04AtanUp_exact q11EdgeS003G025082P04AtanH0_exact q11EdgeS003G025082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P04AtanDown = N3.frac (-15061059679) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G025082P04AtanUp = N3.frac (-30122119357) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P04AtanH0 = N3.frac (8735603870276994541484027637283085851248073662174012228309147950369669864876099841095327794770504602804168837104417943557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_de6414a6f55f83ac
  have hBridge7 : q11EdgeS003G025082P04AtanP6 = N3.frac (136227991274374754229502974724534540954350500268626581968369256479397961671267141685293578633035914988337263334596870202241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9c0c687054c7689e
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-15061059679 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15061059678 rfl
  have hBridge11 : q11EdgeS003G025082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-15061059679 : Int) * (8735603870276994541484027637283085851248073662174012228309147950369669864876099841095327794770504602804168837104417943557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-131567451222345189050048181470405921422927754059790883053439850542158127946426805647499148645106033931777777605621668202470430538203 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanH0) = N3.frac (-131567451222345189050048181470405921422927754059790883053439850542158127946426805647499148645106033931777777605621668202470430538203) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G025082P04AtanDown) = N3.frac (15061059679) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-15061059679) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (15061059679 : Int) * (136227991274374754229502974724534540954350500268626581968369256479397961671267141685293578633035914988337263334596870202241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2051737906533649436861501964834243306810342499229290482391394662145070134721909000473955224427633156589718112061902007522568500540639 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G025082P04AtanDown) * q11EdgeS003G025082P04AtanP6) = N3.frac (2051737906533649436861501964834243306810342499229290482391394662145070134721909000473955224427633156589718112061902007522568500540639) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2051737906533649436861501964834243306810342499229290482391394662145070134721909000473955224427633156589718112061902007522568500540639 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2051737906533649436861501964834243306810342499229290482391394662145070134721909000473955224427633156589718112061902007522568500540639 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G025082P04AtanDown) * q11EdgeS003G025082P04AtanP6) / (13 : Rat)) = N3.frac (2051737906533649436861501964834243306810342499229290482391394662145070134721909000473955224427633156589718112061902007522568500540639) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-131567451222345189050048181470405921422927754059790883053439850542158127946426805647499148645106033931777777605621668202470430538203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2051737906533649436861501964834243306810342499229290482391394662145070134721909000473955224427633156589718112061902007522568500540639 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-516929688611639558899188637160306512104263185747998451761621062855634809743500965786504518537620666636007608193149436016085952785948772385071443147094449751 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanH0) - (((-q11EdgeS003G025082P04AtanDown) * q11EdgeS003G025082P04AtanP6) / (13 : Rat))) = N3.frac (-516929688611639558899188637160306512104263185747998451761621062855634809743500965786504518537620666636007608193149436016085952785948772385071443147094449751) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-131567451222345189050048181470405921422927754059790883053439850542158127946426805647499148645106033931777777605621668202470430538203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2051737906533649436861501964834243306810342499229290482391394662145070134721909000473955224427633156589718112061902007522568500540639 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-516929688611639558884970093468028321506812977131697145645425389335975826700528600777839182503997837262723098487865938240919206269359791472940043438347821481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanH0) + (((-q11EdgeS003G025082P04AtanDown) * q11EdgeS003G025082P04AtanP6) / (13 : Rat))) = N3.frac (-516929688611639558884970093468028321506812977131697145645425389335975826700528600777839182503997837262723098487865938240919206269359791472940043438347821481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-30122119357 : Int) * 549755813888 - (-15061059679 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G025082P04AtanUp - q11EdgeS003G025082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-516929688611639558884970093468028321506812977131697145645425389335975826700528600777839182503997837262723098487865938240919206269359791472940043438347821481 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-516929688594474133659264054642029292305637052297414235081906880364973540903858084423452421962210826958463455440881758051421676810335688193585363163491639721 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanH0) + (((-q11EdgeS003G025082P04AtanDown) * q11EdgeS003G025082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P04AtanUp - q11EdgeS003G025082P04AtanDown)) = N3.frac (-516929688594474133659264054642029292305637052297414235081906880364973540903858084423452421962210826958463455440881758051421676810335688193585363163491639721) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G025082P04AtanSeries.lo = N3.frac (-516929688611639558899188637160306512104263185747998451761621062855634809743500965786504518537620666636007608193149436016085952785948772385071443147094449751) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb7d841afd295ce1
  have hBridge53 : q11EdgeS003G025082P04AtanSeries.hi = N3.frac (-516929688594474133659264054642029292305637052297414235081906880364973540903858084423452421962210826958463455440881758051421676810335688193585363163491639721) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9947925514e0bd3b
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-516929688611639558899188637160306512104263185747998451761621062855634809743500965786504518537620666636007608193149436016085952785948772385071443147094449751 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-516929688611639558899188637160306512104263185747998451761621062855634809743500965786504518537620666636007608193149436016085952785948772385071443147094449751 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanH0) - (((-q11EdgeS003G025082P04AtanDown) * q11EdgeS003G025082P04AtanP6) / (13 : Rat))) = q11EdgeS003G025082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-516929688594474133659264054642029292305637052297414235081906880364973540903858084423452421962210826958463455440881758051421676810335688193585363163491639721 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-516929688594474133659264054642029292305637052297414235081906880364973540903858084423452421962210826958463455440881758051421676810335688193585363163491639721 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G025082P04AtanDown * q11EdgeS003G025082P04AtanH0) + (((-q11EdgeS003G025082P04AtanDown) * q11EdgeS003G025082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P04AtanUp - q11EdgeS003G025082P04AtanDown)) = q11EdgeS003G025082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_333f66d9290871f0 : q11EdgeS003G025082P04AtanShifted.lo = N3.frac (391645035056720772679166775723899248525499831123718593014777819809331863492879450749549974727208213841025180214201084304315588724101446673292969712457855407841128084158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51765683b8d4f1cb : q11EdgeS003G025082P04AtanShifted.hi = N3.frac (391645035058357795200917392921035530272890638342589291262256632463583705163951957219284169041337687756189334218043026926589307442760249249503972916975870159056330318661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanShifted_exact : atanS q11EdgeS003G025082P04AtanReduced = q11EdgeS003G025082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082P04AtanReduced q11EdgeS003G025082P04AtanRatio q11EdgeS003G025082P04AtanIndex q11EdgeS003G025082P04AtanSeries q11EdgeS003G025082P04AtanShifted
    q11EdgeS003G025082P04AtanIndex_exact q11EdgeS003G025082P04AtanRatio_exact q11EdgeS003G025082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G025082P04AtanSeries.lo = N3.frac (-516929688611639558899188637160306512104263185747998451761621062855634809743500965786504518537620666636007608193149436016085952785948772385071443147094449751) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb7d841afd295ce1
  have hBridge9 : q11EdgeS003G025082P04AtanSeries.hi = N3.frac (-516929688594474133659264054642029292305637052297414235081906880364973540903858084423452421962210826958463455440881758051421676810335688193585363163491639721) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9947925514e0bd3b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-516929688611639558899188637160306512104263185747998451761621062855634809743500965786504518537620666636007608193149436016085952785948772385071443147094449751 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (391645035056720772679166775723899248525499831123718593014777819809331863492879450749549974727208213841025180214201084304315588724101446673292969712457855407841128084158297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G025082P04AtanSeries.lo) = N3.frac (391645035056720772679166775723899248525499831123718593014777819809331863492879450749549974727208213841025180214201084304315588724101446673292969712457855407841128084158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-516929688594474133659264054642029292305637052297414235081906880364973540903858084423452421962210826958463455440881758051421676810335688193585363163491639721 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (391645035058357795200917392921035530272890638342589291262256632463583705163951957219284169041337687756189334218043026926589307442760249249503972916975870159056330318661799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G025082P04AtanSeries.hi) = N3.frac (391645035058357795200917392921035530272890638342589291262256632463583705163951957219284169041337687756189334218043026926589307442760249249503972916975870159056330318661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G025082P04AtanShifted.lo = N3.frac (391645035056720772679166775723899248525499831123718593014777819809331863492879450749549974727208213841025180214201084304315588724101446673292969712457855407841128084158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_333f66d9290871f0
  have hBridge21 : q11EdgeS003G025082P04AtanShifted.hi = N3.frac (391645035058357795200917392921035530272890638342589291262256632463583705163951957219284169041337687756189334218043026926589307442760249249503972916975870159056330318661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51765683b8d4f1cb
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (391645035056720772679166775723899248525499831123718593014777819809331863492879450749549974727208213841025180214201084304315588724101446673292969712457855407841128084158297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (391645035056720772679166775723899248525499831123718593014777819809331863492879450749549974727208213841025180214201084304315588724101446673292969712457855407841128084158297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G025082P04AtanSeries.lo) = q11EdgeS003G025082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (391645035058357795200917392921035530272890638342589291262256632463583705163951957219284169041337687756189334218043026926589307442760249249503972916975870159056330318661799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (391645035058357795200917392921035530272890638342589291262256632463583705163951957219284169041337687756189334218043026926589307442760249249503972916975870159056330318661799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G025082P04AtanSeries.hi) = q11EdgeS003G025082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G025082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_20684fd240954372 : q11EdgeS003G025082P04AtanPositive.lo = N3.frac (2435671002351370833946173504035189867301503015701835337386154296085319756040235256233914799183746217454586645518023024637159376085039078803120999248382399389708918672078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04ad72dc34f52c77 : q11EdgeS003G025082P04AtanPositive.hi = N3.frac (2435671002353007856476923747693061116732899201942532158913149627353097589742696609119413785176284417280683227580264646993250336666889162104344831513026720752867918729169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P04AtanPositive_exact : atanP q11EdgeS003G025082P04AtanMagnitude = q11EdgeS003G025082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082P04AtanMagnitude q11EdgeS003G025082P04AtanReduced q11EdgeS003G025082P04AtanShifted q11EdgeS003G025082P04AtanPositive
    q11EdgeS003G025082P04AtanReduced_exact q11EdgeS003G025082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P04AtanMagnitude = N3.frac (8169984499049138262211) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (1 : Int) * 1806300669650000000000 < (8169984499049138262211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6363683829399138262210 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082P04AtanShifted.lo = N3.frac (391645035056720772679166775723899248525499831123718593014777819809331863492879450749549974727208213841025180214201084304315588724101446673292969712457855407841128084158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_333f66d9290871f0
  have hBridge24 : q11EdgeS003G025082P04AtanShifted.hi = N3.frac (391645035058357795200917392921035530272890638342589291262256632463583705163951957219284169041337687756189334218043026926589307442760249249503972916975870159056330318661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51765683b8d4f1cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (391645035058357795200917392921035530272890638342589291262256632463583705163951957219284169041337687756189334218043026926589307442760249249503972916975870159056330318661799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2435671002351370833946173504035189867301503015701835337386154296085319756040235256233914799183746217454586645518023024637159376085039078803120999248382399389708918672078681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P04AtanShifted.hi) = N3.frac (2435671002351370833946173504035189867301503015701835337386154296085319756040235256233914799183746217454586645518023024637159376085039078803120999248382399389708918672078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (391645035056720772679166775723899248525499831123718593014777819809331863492879450749549974727208213841025180214201084304315588724101446673292969712457855407841128084158297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2435671002353007856476923747693061116732899201942532158913149627353097589742696609119413785176284417280683227580264646993250336666889162104344831513026720752867918729169063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P04AtanShifted.lo) = N3.frac (2435671002353007856476923747693061116732899201942532158913149627353097589742696609119413785176284417280683227580264646993250336666889162104344831513026720752867918729169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082P04AtanPositive.lo = N3.frac (2435671002351370833946173504035189867301503015701835337386154296085319756040235256233914799183746217454586645518023024637159376085039078803120999248382399389708918672078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20684fd240954372
  have hBridge46 : q11EdgeS003G025082P04AtanPositive.hi = N3.frac (2435671002353007856476923747693061116732899201942532158913149627353097589742696609119413785176284417280683227580264646993250336666889162104344831513026720752867918729169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04ad72dc34f52c77
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2435671002351370833946173504035189867301503015701835337386154296085319756040235256233914799183746217454586645518023024637159376085039078803120999248382399389708918672078681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2435671002351370833946173504035189867301503015701835337386154296085319756040235256233914799183746217454586645518023024637159376085039078803120999248382399389708918672078681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P04AtanShifted.hi) = q11EdgeS003G025082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2435671002353007856476923747693061116732899201942532158913149627353097589742696609119413785176284417280683227580264646993250336666889162104344831513026720752867918729169063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2435671002353007856476923747693061116732899201942532158913149627353097589742696609119413785176284417280683227580264646993250336666889162104344831513026720752867918729169063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P04AtanShifted.lo) = q11EdgeS003G025082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082P04AtanValue_exact : atanI q11EdgeS003G025082P04AtanArgument = q11EdgeS003G025082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082P04AtanArgument q11EdgeS003G025082P04AtanMagnitude q11EdgeS003G025082P04AtanPositive q11EdgeS003G025082P04AtanValue
    q11EdgeS003G025082P04AtanMagnitude_exact q11EdgeS003G025082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P04AtanArgument = N3.frac (8169984499049138262211) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (0 : Int) * 1806300669650000000000 ≤ (8169984499049138262211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8169984499049138262211 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P04AtanPositive.lo = N3.frac (2435671002351370833946173504035189867301503015701835337386154296085319756040235256233914799183746217454586645518023024637159376085039078803120999248382399389708918672078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20684fd240954372
  have hBridge10 : q11EdgeS003G025082P04AtanPositive.hi = N3.frac (2435671002353007856476923747693061116732899201942532158913149627353097589742696609119413785176284417280683227580264646993250336666889162104344831513026720752867918729169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04ad72dc34f52c77
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1487866524353 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2435671002351370833946173504035189867301503015701835337386154296085319756040235256233914799183746217454586645518023024637159376085039078803120999248382399389708918672078681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 351870358596371996082721183028123814188215286389259958648953360632607762526996129347441098577056312516835136338072370833188156266790979222511492229674151962030907857043456 rfl
  have hInt13 : (2435671002351370833946173504035189867301503015701835337386154296085319756040235256233914799183746217454586645518023024637159376085039078803120999248382399389708918672078681 : Int) * 1099511627776 < ((1487866524353 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1448054933550621540718354621337100841715088436315938447628815922520350573154749052839044513102879634246613236300183774169377655758470343166248072287701848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G025082P04AtanPositive.lo) = N3.frac (1487866524353) 1099511627776 := root129_rdn_cert (1487866524353 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1487866524355 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2435671002353007856476923747693061116732899201942532158913149627353097589742696609119413785176284417280683227580264646993250336666889162104344831513026720752867918729169063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 351870373940565878056283276008234332151927937340056160957939750003964395711395581814054567549333433198635907864460603500059516371341203057618123394101542237953751030693887 rfl
  have hInt17 : (2435671002353007856476923747693061116732899201942532158913149627353097589742696609119413785176284417280683227580264646993250336666889162104344831513026720752867918729169063 : Int) * 1099511627776 ≤ (1487866524355 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1448054918206427658744792528356990323751375785365142245319829533148993939970349600372431044130602513564812464773795541502506295653920119331141441123274457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G025082P04AtanPositive.hi) = N3.frac (1487866524355) 1099511627776 := root129_rup_cert (1487866524355 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082P04AtanValue.lo = N3.frac (1487866524353) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G025082P04AtanValue.hi = N3.frac (1487866524355) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1487866524353 : Int) * 1099511627776 = (1487866524353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082P04AtanPositive.lo) = q11EdgeS003G025082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1487866524355 : Int) * 1099511627776 = (1487866524355 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082P04AtanPositive.hi) = q11EdgeS003G025082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082P04 : EV := ⟨⟨((-184510008021 : Rat) / 549755813888), ((-184510008001 : Rat) / 549755813888)⟩, ⟨((1078200315801 : Rat) / 2199023255552), ((1078200315849 : Rat) / 2199023255552)⟩, ⟨((1487866524353 : Rat) / 1099511627776), ((1487866524355 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G025082P04AtU_exact : edge q11EdgeS003G025082P04U q11EdgeS003G025082Y = q11EdgeS003G025082P04 := by
  refine q11Edge082_exact q11EdgeS003G025082P04U q11EdgeS003G025082Y q11EdgeS003G025082P04LogArgument q11EdgeS003G025082P04AtanArgument q11EdgeS003G025082P04LogValue q11EdgeS003G025082P04AtanValue q11EdgeS003G025082P04
    q11EdgeS003G025082P04LogArgument_exact q11EdgeS003G025082P04AtanArgument_exact q11EdgeS003G025082P04LogValue_exact q11EdgeS003G025082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P04U = N3.frac (8169984499049138262211) (5124434015719686445000) := rfl
  have hBridge5 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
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
  have hInt17 : 0 < (5124434015719686445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5124434015719686444999 rfl
  have hInt18 : (0 : Int) * 5124434015719686445000 ≤ (8169984499049138262211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8169984499049138262211 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082P04LogValue.lo = N3.frac (1078200315801) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G025082P04LogValue.hi = N3.frac (1078200315849) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1078200315801 : Int) * (2199023255552 : Int) = (1078200315801 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.lo) = N3.frac (1078200315801) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1078200315849 : Int) * (2199023255552 : Int) = (1078200315849 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.hi) = N3.frac (1078200315849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082P04AtanValue.lo = N3.frac (1487866524353) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G025082P04AtanValue.hi = N3.frac (1487866524355) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1078200315801 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1120822939751 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1120822939751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8169984499049138262211 : Int) * (-1120822939751 : Int) * (11268749572109313630540545392640000 : Int) = (-9157106043944356211254588493049461 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9157106043944356211254588493049461) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (1487866524353 : Int) * (8803710603210401273859801088 : Int) = (4199272342638503020291328125 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082P04AtanValue.lo) = N3.frac (4199272342638503020291328125) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9157106043944356211254588493049461 : Int) * 8803710603210401273859801088 + (4199272342638503020291328125 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (-3782037445367072345281688493049461 : Int) * 11268749572109313630540545392640000 * 8803710603210401273859801088 := rfl
  have hBridge57 : ((q11EdgeS003G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P04AtanValue.lo)) = N3.frac (-3782037445367072345281688493049461) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1078200315849 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1120822939703 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1120822939703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8169984499049138262211 : Int) * (-1120822939703 : Int) * (11268749572109313630540545392640000 : Int) = (-9157106043552196955300229856463333 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9157106043552196955300229856463333) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (1487866524355 : Int) * (8803710603210401273859801088 : Int) = (4199272342644147709883984375 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082P04AtanValue.hi) = N3.frac (4199272342644147709883984375) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9157106043552196955300229856463333 : Int) * 8803710603210401273859801088 + (4199272342644147709883984375 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (-3782037444967687886648729856463333 : Int) * 11268749572109313630540545392640000 * 8803710603210401273859801088 := rfl
  have hBridge77 : ((q11EdgeS003G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P04AtanValue.hi)) = N3.frac (-3782037444967687886648729856463333) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-369020016042 : Int) * 11268749572109313630540545392640000 ≤ (-3782037445367072345281688493049461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7725167527458093684860662541451264 rfl
  have hInt80 : (-3782037445367072345281688493049461 : Int) * 1099511627776 < ((-369020016042 : Int)+1) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3543582044651219945679882851188735 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P04AtanValue.lo))) = N3.frac (-369020016042) 1099511627776 := root129_rdn_cert (-369020016042 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-369020016002 : Int)-1) * 11268749572109313630540545392640000 < (-3782037444967687886648729856463333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7371790435155748329470617129582591 rfl
  have hInt84 : (-3782037444967687886648729856463333 : Int) * 1099511627776 ≤ (-369020016002 : Int) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3896959136953565301069928263057408 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P04AtanValue.hi))) = N3.frac (-369020016002) 1099511627776 := root129_rup_cert (-369020016002 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082P04.g.lo = N3.frac (-184510008021) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-369020016042 : Int) * 549755813888 = (-184510008021 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P04AtanValue.lo))) = q11EdgeS003G025082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082P04.g.hi = N3.frac (-184510008001) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-369020016002 : Int) * 549755813888 = (-184510008001 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P04AtanValue.hi))) = q11EdgeS003G025082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082P04.l.lo = N3.frac (1078200315801) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1078200315801 : Int) * 2199023255552 = (1078200315801 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.lo) = q11EdgeS003G025082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082P04.l.hi = N3.frac (1078200315849) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1078200315849 : Int) * 2199023255552 = (1078200315849 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P04LogValue.hi) = q11EdgeS003G025082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082P04.a.lo = N3.frac (1487866524353) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1487866524353 : Int) * 1099511627776 = (1487866524353 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G025082P04AtanValue.lo = q11EdgeS003G025082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082P04.a.hi = N3.frac (1487866524355) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1487866524355 : Int) * 1099511627776 = (1487866524355 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G025082P04AtanValue.hi = q11EdgeS003G025082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082P04_exact : edge (q11EdgeS003G025082X - pinnedEdge 4) q11EdgeS003G025082Y = q11EdgeS003G025082P04 := by
  rw [q11EdgeS003G025082P04U_exact]
  exact q11EdgeS003G025082P04AtU_exact

end Li2Lean.P0.Q11Data
end
