/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G027.Coordinates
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
def q11EdgeS004G027082P03U : Rat := ((2016797078233957471119 : Rat) / 1520837102381375811250)
def q11EdgeS004G027082P03LogArgument : Rat := ((5842841515520743687033029528856397719112161 : Rat) / 2312945491979779371254145504406595626562500)
def q11EdgeS004G027082P03AtanArgument : Rat := ((2016797078233957471119 : Rat) / 1332430508787500000000)
theorem q11EdgeS004G027082P03U_exact : q11EdgeS004G027082X - pinnedEdge 3 = q11EdgeS004G027082P03U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1520837102381375811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 32 - (20 : Int) * 6083348409525503245000) * (1520837102381375811250 : Int) = (2016797078233957471119 : Int) * 6083348409525503245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G027082X - pinnedEdge 3) = N3.frac (2016797078233957471119) (1520837102381375811250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082P03U = N3.frac (2016797078233957471119) (1520837102381375811250) := rfl
  have hInt9 : (1520837102381375811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1520837102381375811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2016797078233957471119 : Int) * 1520837102381375811250 = (2016797078233957471119 : Int) * 1520837102381375811250 := rfl
  have hBridge12 : (q11EdgeS004G027082X - pinnedEdge 3) = q11EdgeS004G027082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082P03LogArgument_exact : q11EdgeS004G027082P03U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082P03LogArgument := by
  have hBridge1 : q11EdgeS004G027082P03U = N3.frac (2016797078233957471119) (1520837102381375811250) := rfl
  have hInt2 : (1520837102381375811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1520837102381375811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2312945491979779371254145504406595626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2016797078233957471119 : Int) * (2016797078233957471119 : Int) * (2312945491979779371254145504406595626562500 : Int) = (4067470454773027572312873278856397719112161 : Int) * 1520837102381375811250 * 1520837102381375811250 := rfl
  have hBridge6 : (q11EdgeS004G027082P03U * q11EdgeS004G027082P03U) = N3.frac (4067470454773027572312873278856397719112161) (2312945491979779371254145504406595626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03U ^ 2) = (q11EdgeS004G027082P03U * q11EdgeS004G027082P03U) := pow_two q11EdgeS004G027082P03U
  have hBridge8 : (q11EdgeS004G027082P03U ^ 2) = N3.frac (4067470454773027572312873278856397719112161) (2312945491979779371254145504406595626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt10 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1065944407030000000 : Int) * (1065944407030000000 : Int) * (1480285114867058797602653122820221201 : Int) = (1136237478878538313420900000000000000 : Int) * 1216669681905100649 * 1216669681905100649 := rfl
  have hBridge14 : (q11EdgeS004G027082Y * q11EdgeS004G027082Y) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G027082Y ^ 2) = (q11EdgeS004G027082Y * q11EdgeS004G027082Y) := pow_two q11EdgeS004G027082Y
  have hBridge16 : (q11EdgeS004G027082Y ^ 2) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := hBridge15.trans hBridge14
  have hInt17 : (2312945491979779371254145504406595626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2312945491979779371254145504406595626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4067470454773027572312873278856397719112161 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 2312945491979779371254145504406595626562500) * (2312945491979779371254145504406595626562500 : Int) = (5842841515520743687033029528856397719112161 : Int) * 2312945491979779371254145504406595626562500 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082P03U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (5842841515520743687033029528856397719112161) (2312945491979779371254145504406595626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082P03LogArgument = N3.frac (5842841515520743687033029528856397719112161) (2312945491979779371254145504406595626562500) := rfl
  have hInt23 : (2312945491979779371254145504406595626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2312945491979779371254145504406595626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5842841515520743687033029528856397719112161 : Int) * 2312945491979779371254145504406595626562500 = (5842841515520743687033029528856397719112161 : Int) * 2312945491979779371254145504406595626562500 := rfl
  have hBridge26 : ((q11EdgeS004G027082P03U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082P03AtanArgument_exact : q11EdgeS004G027082P03U / q11EdgeS004G027082Y = q11EdgeS004G027082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G027082P03U = N3.frac (2016797078233957471119) (1520837102381375811250) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (1520837102381375811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1332430508787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2016797078233957471119 : Int) * 1216669681905100649 * (1332430508787500000000 : Int) = (2016797078233957471119 : Int) * 1520837102381375811250 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082P03U / q11EdgeS004G027082Y) = N3.frac (2016797078233957471119) (1332430508787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082P03AtanArgument = N3.frac (2016797078233957471119) (1332430508787500000000) := rfl
  have hInt10 : (1332430508787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1332430508787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2016797078233957471119 : Int) * 1332430508787500000000 = (2016797078233957471119 : Int) * 1332430508787500000000 := rfl
  have hBridge13 : (q11EdgeS004G027082P03U / q11EdgeS004G027082Y) = q11EdgeS004G027082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082P03LogK : Int := 1
def q11EdgeS004G027082P03LogDown : Rat := ((173595535645 : Rat) / 137438953472)
def q11EdgeS004G027082P03LogUp : Rat := ((1388764285161 : Rat) / 1099511627776)
def q11EdgeS004G027082P03LogY : Rat := ((36156582173 : Rat) / 311034489117)
theorem q11EdgeS004G027082P03LogK_exact : logRed q11EdgeS004G027082P03LogArgument = q11EdgeS004G027082P03LogK := by
  have hBridge1 : q11EdgeS004G027082P03LogArgument = N3.frac (5842841515520743687033029528856397719112161) (2312945491979779371254145504406595626562500) := rfl
  have hInt2 : (2312945491979779371254145504406595626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-258625166939610751843398589538083757557559 : Int) * 5842841515520743687033029528856397719112161 + (653325323745437953720856397803765590000374 : Int) * 2312945491979779371254145504406595626562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082P03LogArgument.num = (5842841515520743687033029528856397719112161 : Int) ∧ q11EdgeS004G027082P03LogArgument.den = (2312945491979779371254145504406595626562500 : Nat) := N3.canonical hInt2 (-258625166939610751843398589538083757557559) (653325323745437953720856397803765590000374) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5842841515520743687033029528856397719112161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5842841515520743687033029528856397719112161 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5842841515520743687033029528856397719112161 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2312945491979779371254145504406595626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2312945491979779371254145504406595626562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2312945491979779371254145504406595626562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2312945491979779371254145504406595626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9251781967919117485016582017626382506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5842841515520743687033029528856397719112161 : Int) * 1 * (9251781967919117485016582017626382506250000 : Int) = (5842841515520743687033029528856397719112161 : Int) * 2312945491979779371254145504406595626562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082P03LogArgument / pow2z (2 : Int)) = N3.frac (5842841515520743687033029528856397719112161) (9251781967919117485016582017626382506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (9251781967919117485016582017626382506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9251781967919117485016582017626382506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5842841515520743687033029528856397719112161 : Int) * 3 ≤ (4 : Int) * 9251781967919117485016582017626382506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19478603325114238878967239483936336867663517 rfl
  have hBridge42 : (q11EdgeS004G027082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (9251781967919117485016582017626382506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9251781967919117485016582017626382506249999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (5842841515520743687033029528856397719112161 : Int) * 3 < (2 : Int) * 9251781967919117485016582017626382506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 975039389276003908934075448683571855163516 rfl
  have hBridge46 : (q11EdgeS004G027082P03LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G027082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5842841515520743687033029528856397719112161 : Int) - (Nat.log2 2312945491979779371254145504406595626562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G027082P03LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G027082P03LogDown_exact : rdn (q11EdgeS004G027082P03LogArgument / pow2z q11EdgeS004G027082P03LogK) = q11EdgeS004G027082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G027082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P03LogArgument = N3.frac (5842841515520743687033029528856397719112161) (2312945491979779371254145504406595626562500) := rfl
  have hInt10 : (2312945491979779371254145504406595626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4625890983959558742508291008813191253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5842841515520743687033029528856397719112161 : Int) * 1 * (4625890983959558742508291008813191253125000 : Int) = (5842841515520743687033029528856397719112161 : Int) * 2312945491979779371254145504406595626562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P03LogArgument / pow2z q11EdgeS004G027082P03LogK) = N3.frac (5842841515520743687033029528856397719112161) (4625890983959558742508291008813191253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4625890983959558742508291008813191253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1388764285160 : Int) * 4625890983959558742508291008813191253125000 ≤ (5842841515520743687033029528856397719112161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 718036235206932921865409268160525501983936 rfl
  have hInt18 : (5842841515520743687033029528856397719112161 : Int) * 1099511627776 < ((1388764285160 : Int)+1) * 4625890983959558742508291008813191253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3907854748752625820642881740652665751141063 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082P03LogArgument / pow2z q11EdgeS004G027082P03LogK)) = N3.frac (1388764285160) 1099511627776 := root129_rdn_cert (1388764285160 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P03LogDown = N3.frac (173595535645) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1388764285160 : Int) * 137438953472 = (173595535645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082P03LogArgument / pow2z q11EdgeS004G027082P03LogK)) = q11EdgeS004G027082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P03LogUp_exact : rup (q11EdgeS004G027082P03LogArgument / pow2z q11EdgeS004G027082P03LogK) = q11EdgeS004G027082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G027082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P03LogArgument = N3.frac (5842841515520743687033029528856397719112161) (2312945491979779371254145504406595626562500) := rfl
  have hInt10 : (2312945491979779371254145504406595626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4625890983959558742508291008813191253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5842841515520743687033029528856397719112161 : Int) * 1 * (4625890983959558742508291008813191253125000 : Int) = (5842841515520743687033029528856397719112161 : Int) * 2312945491979779371254145504406595626562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P03LogArgument / pow2z q11EdgeS004G027082P03LogK) = N3.frac (5842841515520743687033029528856397719112161) (4625890983959558742508291008813191253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4625890983959558742508291008813191253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1388764285161 : Int)-1) * 4625890983959558742508291008813191253125000 < (5842841515520743687033029528856397719112161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 718036235206932921865409268160525501983935 rfl
  have hInt18 : (5842841515520743687033029528856397719112161 : Int) * 1099511627776 ≤ (1388764285161 : Int) * 4625890983959558742508291008813191253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3907854748752625820642881740652665751141064 rfl
  have hBridge19 : (rup (q11EdgeS004G027082P03LogArgument / pow2z q11EdgeS004G027082P03LogK)) = N3.frac (1388764285161) 1099511627776 := root129_rup_cert (1388764285161 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P03LogUp = N3.frac (1388764285161) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1388764285161 : Int) * 1099511627776 = (1388764285161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082P03LogArgument / pow2z q11EdgeS004G027082P03LogK)) = q11EdgeS004G027082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P03LogY_exact : logCoordinate q11EdgeS004G027082P03LogDown = q11EdgeS004G027082P03LogY := by
  have hBridge1 : q11EdgeS004G027082P03LogDown = N3.frac (173595535645) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((173595535645 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (36156582173 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082P03LogDown - (1 : Rat)) = N3.frac (36156582173) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((173595535645 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (311034489117 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082P03LogDown + (1 : Rat)) = N3.frac (311034489117) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36156582173 : Int) * 137438953472 * (311034489117 : Int) = (36156582173 : Int) * 137438953472 * (311034489117 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082P03LogDown - (1 : Rat)) / (q11EdgeS004G027082P03LogDown + (1 : Rat))) = N3.frac (36156582173) (311034489117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082P03LogDown = ((q11EdgeS004G027082P03LogDown - (1 : Rat)) / (q11EdgeS004G027082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082P03LogDown = N3.frac (36156582173) (311034489117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt23 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36156582173 : Int) * 311034489117 = (36156582173 : Int) * 311034489117 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082P03LogDown = q11EdgeS004G027082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082P03LogH0 : Rat := ((1092427802476015008468043230868900194419496198648474640968104671318236612415908633089334976951942473056516518022026916 : Rat) / 1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955)
def q11EdgeS004G027082P03LogH1 : Rat := ((3777702049684055022992284441004574507834039488402173173678197638229979430907702746333604908409 : Rat) / 11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595)
def q11EdgeS004G027082P03LogH2 : Rat := ((23465872480568307811913282212297556875586911830449864131345475827547936 : Rat) / 116195889772908698955169003190139744871930463737134139124461635078770355)
def q11EdgeS004G027082P03LogH3 : Rat := ((34681373436342683628182474264953698366196770637 : Rat) / 240216958873525688327549847779810636612126695839)
def q11EdgeS004G027082P03LogH4 : Rat := ((39849358278996341424220 : Rat) / 354722329207668368612193)
def q11EdgeS004G027082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P03LogP1 : Rat := ((1307298434432901401929 : Rat) / 96742453420273191439689)
def q11EdgeS004G027082P03LogP2 : Rat := ((1709029196670715005823776182164093604921041 : Rat) / 9359102293773728116657786277135479348524416721)
def q11EdgeS004G027082P03LogP3 : Rat := ((2234211193207744875950068668309548409522246999645696102250088089 : Rat) / 905422517710976874975342882001088921079977639510136149021778974639769)
def q11EdgeS004G027082P03LogP4 : Rat := ((2920780795072949470746145671612888985330645791817090008572279844066906691091844523681 : Rat) / 87592795745320659031139573283792001415168088812566444806647332962882875809157768713264391841)
def q11EdgeS004G027082P03LogP5 : Rat := ((3818332160720551859781944129746393059653077116186650661528130557010549880712763515427737245554006139580649 : Rat) / 8473941962343187641259771162551595437783173171655964892946716157060627544012512368016302165467886126457941815177449)
def q11EdgeS004G027082P03LogP6 : Rat := ((4991699655854775103315237789195104310041301724026937271496738613937942564135093250134754784868735562392746034510402208259671921 : Rat) / 819789935578084232843426647068624198927959294219112717226436467743707718441111707941197596509070398280327885755057163555521701243316373361)
theorem q11EdgeS004G027082P03LogH6_exact : hsum (q11EdgeS004G027082P03LogY ^ 2) 6 0 = q11EdgeS004G027082P03LogH6 := by
  have hBridge1 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt2 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge6 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge8 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082P03LogH5_exact : hsum (q11EdgeS004G027082P03LogY ^ 2) 5 1 = q11EdgeS004G027082P03LogH5 := by
  have hBridge1 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt2 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge6 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge8 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1307298434432901401929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 96742453420273191439689 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH6)) = q11EdgeS004G027082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P03LogY ^ 2) 5 0 q11EdgeS004G027082P03LogH6 q11EdgeS004G027082P03LogH5 q11EdgeS004G027082P03LogH6_exact hBridge32
theorem q11EdgeS004G027082P03LogH4_exact : hsum (q11EdgeS004G027082P03LogY ^ 2) 4 2 = q11EdgeS004G027082P03LogH4 := by
  have hBridge1 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt2 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge6 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge8 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P03LogH4 = N3.frac (39849358278996341424220) (354722329207668368612193) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1064166987623005105836579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1307298434432901401929 : Int) * (1 : Int) * (1064166987623005105836579 : Int) = (1307298434432901401929 : Int) * 96742453420273191439689 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH5) = N3.frac (1307298434432901401929) (1064166987623005105836579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1064166987623005105836579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354722329207668368612193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1064166987623005105836579 + (1307298434432901401929 : Int) * 9) * (354722329207668368612193 : Int) = (39849358278996341424220 : Int) * 9 * 1064166987623005105836579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH5)) = N3.frac (39849358278996341424220) (354722329207668368612193) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354722329207668368612193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354722329207668368612193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39849358278996341424220 : Int) * 354722329207668368612193 = (39849358278996341424220 : Int) * 354722329207668368612193 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH5)) = q11EdgeS004G027082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P03LogY ^ 2) 4 1 q11EdgeS004G027082P03LogH5 q11EdgeS004G027082P03LogH4 q11EdgeS004G027082P03LogH5_exact hBridge32
theorem q11EdgeS004G027082P03LogH3_exact : hsum (q11EdgeS004G027082P03LogY ^ 2) 3 3 = q11EdgeS004G027082P03LogH3 := by
  have hBridge1 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt2 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge6 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge8 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P03LogH3 = N3.frac (34681373436342683628182474264953698366196770637) (240216958873525688327549847779810636612126695839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P03LogH4 = N3.frac (39849358278996341424220) (354722329207668368612193) := rfl
  have hInt19 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354722329207668368612193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34316708410503669761078549682830090944589527977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1307298434432901401929 : Int) * (39849358278996341424220 : Int) * (34316708410503669761078549682830090944589527977 : Int) = (52095003691287695300560654589086774515320380 : Int) * 96742453420273191439689 * 354722329207668368612193 := rfl
  have hBridge23 : ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH4) = N3.frac (52095003691287695300560654589086774515320380) (34316708410503669761078549682830090944589527977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34316708410503669761078549682830090944589527977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (240216958873525688327549847779810636612126695839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34316708410503669761078549682830090944589527977 + (52095003691287695300560654589086774515320380 : Int) * 7) * (240216958873525688327549847779810636612126695839 : Int) = (34681373436342683628182474264953698366196770637 : Int) * 7 * 34316708410503669761078549682830090944589527977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH4)) = N3.frac (34681373436342683628182474264953698366196770637) (240216958873525688327549847779810636612126695839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (240216958873525688327549847779810636612126695839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (240216958873525688327549847779810636612126695839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34681373436342683628182474264953698366196770637 : Int) * 240216958873525688327549847779810636612126695839 = (34681373436342683628182474264953698366196770637 : Int) * 240216958873525688327549847779810636612126695839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH4)) = q11EdgeS004G027082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P03LogY ^ 2) 3 2 q11EdgeS004G027082P03LogH4 q11EdgeS004G027082P03LogH3 q11EdgeS004G027082P03LogH4_exact hBridge32
theorem q11EdgeS004G027082P03LogH2_exact : hsum (q11EdgeS004G027082P03LogY ^ 2) 2 4 = q11EdgeS004G027082P03LogH2 := by
  have hBridge1 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt2 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge6 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge8 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P03LogH2 = N3.frac (23465872480568307811913282212297556875586911830449864131345475827547936) (116195889772908698955169003190139744871930463737134139124461635078770355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P03LogH3 = N3.frac (34681373436342683628182474264953698366196770637) (240216958873525688327549847779810636612126695839) := rfl
  have hInt19 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (240216958873525688327549847779810636612126695839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23239177954581739791033800638027948974386092747426827824892327015754071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1307298434432901401929 : Int) * (34681373436342683628182474264953698366196770637 : Int) * (23239177954581739791033800638027948974386092747426827824892327015754071 : Int) = (45338905197313604175896314853921580240163816604607261290629762358773 : Int) * 96742453420273191439689 * 240216958873525688327549847779810636612126695839 := rfl
  have hBridge23 : ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH3) = N3.frac (45338905197313604175896314853921580240163816604607261290629762358773) (23239177954581739791033800638027948974386092747426827824892327015754071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23239177954581739791033800638027948974386092747426827824892327015754071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116195889772908698955169003190139744871930463737134139124461635078770355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23239177954581739791033800638027948974386092747426827824892327015754071 + (45338905197313604175896314853921580240163816604607261290629762358773 : Int) * 5) * (116195889772908698955169003190139744871930463737134139124461635078770355 : Int) = (23465872480568307811913282212297556875586911830449864131345475827547936 : Int) * 5 * 23239177954581739791033800638027948974386092747426827824892327015754071 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH3)) = N3.frac (23465872480568307811913282212297556875586911830449864131345475827547936) (116195889772908698955169003190139744871930463737134139124461635078770355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116195889772908698955169003190139744871930463737134139124461635078770355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116195889772908698955169003190139744871930463737134139124461635078770355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23465872480568307811913282212297556875586911830449864131345475827547936 : Int) * 116195889772908698955169003190139744871930463737134139124461635078770355 = (23465872480568307811913282212297556875586911830449864131345475827547936 : Int) * 116195889772908698955169003190139744871930463737134139124461635078770355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH3)) = q11EdgeS004G027082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P03LogY ^ 2) 2 3 q11EdgeS004G027082P03LogH3 q11EdgeS004G027082P03LogH2 q11EdgeS004G027082P03LogH3_exact hBridge32
theorem q11EdgeS004G027082P03LogH1_exact : hsum (q11EdgeS004G027082P03LogY ^ 2) 1 5 = q11EdgeS004G027082P03LogH1 := by
  have hBridge1 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt2 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge6 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge8 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P03LogH1 = N3.frac (3777702049684055022992284441004574507834039488402173173678197638229979430907702746333604908409) (11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P03LogH2 = N3.frac (23465872480568307811913282212297556875586911830449864131345475827547936) (116195889772908698955169003190139744871930463737134139124461635078770355) := rfl
  have hInt19 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116195889772908698955169003190139744871930463737134139124461635078770355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1307298434432901401929 : Int) * (23465872480568307811913282212297556875586911830449864131345475827547936 : Int) * (11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 : Int) = (30676898356449053326869361642361113962960133642386368060506172595545299071509306932850368544 : Int) * 96742453420273191439689 * 116195889772908698955169003190139744871930463737134139124461635078770355 := rfl
  have hBridge23 : ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH2) = N3.frac (30676898356449053326869361642361113962960133642386368060506172595545299071509306932850368544) (11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 + (30676898356449053326869361642361113962960133642386368060506172595545299071509306932850368544 : Int) * 3) * (11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 : Int) = (3777702049684055022992284441004574507834039488402173173678197638229979430907702746333604908409 : Int) * 3 * 11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH2)) = N3.frac (3777702049684055022992284441004574507834039488402173173678197638229979430907702746333604908409) (11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3777702049684055022992284441004574507834039488402173173678197638229979430907702746333604908409 : Int) * 11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 = (3777702049684055022992284441004574507834039488402173173678197638229979430907702746333604908409 : Int) * 11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH2)) = q11EdgeS004G027082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P03LogY ^ 2) 1 4 q11EdgeS004G027082P03LogH2 q11EdgeS004G027082P03LogH1 q11EdgeS004G027082P03LogH2_exact hBridge32
theorem q11EdgeS004G027082P03LogH0_exact : hsum (q11EdgeS004G027082P03LogY ^ 2) 0 6 = q11EdgeS004G027082P03LogH0 := by
  have hBridge1 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt2 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge6 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge8 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P03LogH0 = N3.frac (1092427802476015008468043230868900194419496198648474640968104671318236612415908633089334976951942473056516518022026916) (1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P03LogH1 = N3.frac (3777702049684055022992284441004574507834039488402173173678197638229979430907702746333604908409) (11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595) := rfl
  have hInt19 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1307298434432901401929 : Int) * (3777702049684055022992284441004574507834039488402173173678197638229979430907702746333604908409 : Int) * (1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 : Int) = (4938583975305927839705931674778779903988974952625813039942764495456077600969545860576199050230420161080651740920961 : Int) * 96742453420273191439689 * 11241075453982817908996245238086640181613238064279360416853074396903302395508580318202263619595 := rfl
  have hBridge23 : ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH1) = N3.frac (4938583975305927839705931674778779903988974952625813039942764495456077600969545860576199050230420161080651740920961) (1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 + (4938583975305927839705931674778779903988974952625813039942764495456077600969545860576199050230420161080651740920961 : Int) * 1) * (1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 : Int) = (1092427802476015008468043230868900194419496198648474640968104671318236612415908633089334976951942473056516518022026916 : Int) * 1 * 1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH1)) = N3.frac (1092427802476015008468043230868900194419496198648474640968104671318236612415908633089334976951942473056516518022026916) (1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1092427802476015008468043230868900194419496198648474640968104671318236612415908633089334976951942473056516518022026916 : Int) * 1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 = (1092427802476015008468043230868900194419496198648474640968104671318236612415908633089334976951942473056516518022026916 : Int) * 1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P03LogY ^ 2) * q11EdgeS004G027082P03LogH1)) = q11EdgeS004G027082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P03LogY ^ 2) 0 5 q11EdgeS004G027082P03LogH1 q11EdgeS004G027082P03LogH0 q11EdgeS004G027082P03LogH1_exact hBridge32
theorem q11EdgeS004G027082P03LogP0_exact : (q11EdgeS004G027082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P03LogP0 := by
  have hBridge1 : q11EdgeS004G027082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082P03LogP1_exact : (q11EdgeS004G027082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P03LogP1 := by
  have hBridge1 : q11EdgeS004G027082P03LogP1 = N3.frac (1307298434432901401929) (96742453420273191439689) := rfl
  have hBridge2 : q11EdgeS004G027082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt4 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge8 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge10 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1307298434432901401929 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 1 * 96742453420273191439689 := rfl
  have hBridge15 : (q11EdgeS004G027082P03LogP0 * (q11EdgeS004G027082P03LogY ^ 2)) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1307298434432901401929 : Int) * 96742453420273191439689 = (1307298434432901401929 : Int) * 96742453420273191439689 := rfl
  have hBridge19 : (q11EdgeS004G027082P03LogP0 * (q11EdgeS004G027082P03LogY ^ 2)) = q11EdgeS004G027082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P03LogY ^ 2) 0 q11EdgeS004G027082P03LogP0 q11EdgeS004G027082P03LogP1 q11EdgeS004G027082P03LogP0_exact hBridge19
theorem q11EdgeS004G027082P03LogP2_exact : (q11EdgeS004G027082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P03LogP2 := by
  have hBridge1 : q11EdgeS004G027082P03LogP2 = N3.frac (1709029196670715005823776182164093604921041) (9359102293773728116657786277135479348524416721) := rfl
  have hBridge2 : q11EdgeS004G027082P03LogP1 = N3.frac (1307298434432901401929) (96742453420273191439689) := rfl
  have hBridge3 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt4 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge8 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge10 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge9.trans hBridge8
  have hInt11 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9359102293773728116657786277135479348524416721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1307298434432901401929 : Int) * (1307298434432901401929 : Int) * (9359102293773728116657786277135479348524416721 : Int) = (1709029196670715005823776182164093604921041 : Int) * 96742453420273191439689 * 96742453420273191439689 := rfl
  have hBridge15 : (q11EdgeS004G027082P03LogP1 * (q11EdgeS004G027082P03LogY ^ 2)) = N3.frac (1709029196670715005823776182164093604921041) (9359102293773728116657786277135479348524416721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9359102293773728116657786277135479348524416721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9359102293773728116657786277135479348524416721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1709029196670715005823776182164093604921041 : Int) * 9359102293773728116657786277135479348524416721 = (1709029196670715005823776182164093604921041 : Int) * 9359102293773728116657786277135479348524416721 := rfl
  have hBridge19 : (q11EdgeS004G027082P03LogP1 * (q11EdgeS004G027082P03LogY ^ 2)) = q11EdgeS004G027082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P03LogY ^ 2) 1 q11EdgeS004G027082P03LogP1 q11EdgeS004G027082P03LogP2 q11EdgeS004G027082P03LogP1_exact hBridge19
theorem q11EdgeS004G027082P03LogP3_exact : (q11EdgeS004G027082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P03LogP3 := by
  have hBridge1 : q11EdgeS004G027082P03LogP3 = N3.frac (2234211193207744875950068668309548409522246999645696102250088089) (905422517710976874975342882001088921079977639510136149021778974639769) := rfl
  have hBridge2 : q11EdgeS004G027082P03LogP2 = N3.frac (1709029196670715005823776182164093604921041) (9359102293773728116657786277135479348524416721) := rfl
  have hBridge3 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt4 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge8 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge10 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge9.trans hBridge8
  have hInt11 : (9359102293773728116657786277135479348524416721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (905422517710976874975342882001088921079977639510136149021778974639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1709029196670715005823776182164093604921041 : Int) * (1307298434432901401929 : Int) * (905422517710976874975342882001088921079977639510136149021778974639769 : Int) = (2234211193207744875950068668309548409522246999645696102250088089 : Int) * 9359102293773728116657786277135479348524416721 * 96742453420273191439689 := rfl
  have hBridge15 : (q11EdgeS004G027082P03LogP2 * (q11EdgeS004G027082P03LogY ^ 2)) = N3.frac (2234211193207744875950068668309548409522246999645696102250088089) (905422517710976874975342882001088921079977639510136149021778974639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (905422517710976874975342882001088921079977639510136149021778974639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (905422517710976874975342882001088921079977639510136149021778974639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2234211193207744875950068668309548409522246999645696102250088089 : Int) * 905422517710976874975342882001088921079977639510136149021778974639769 = (2234211193207744875950068668309548409522246999645696102250088089 : Int) * 905422517710976874975342882001088921079977639510136149021778974639769 := rfl
  have hBridge19 : (q11EdgeS004G027082P03LogP2 * (q11EdgeS004G027082P03LogY ^ 2)) = q11EdgeS004G027082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P03LogY ^ 2) 2 q11EdgeS004G027082P03LogP2 q11EdgeS004G027082P03LogP3 q11EdgeS004G027082P03LogP2_exact hBridge19
theorem q11EdgeS004G027082P03LogP4_exact : (q11EdgeS004G027082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P03LogP4 := by
  have hBridge1 : q11EdgeS004G027082P03LogP4 = N3.frac (2920780795072949470746145671612888985330645791817090008572279844066906691091844523681) (87592795745320659031139573283792001415168088812566444806647332962882875809157768713264391841) := rfl
  have hBridge2 : q11EdgeS004G027082P03LogP3 = N3.frac (2234211193207744875950068668309548409522246999645696102250088089) (905422517710976874975342882001088921079977639510136149021778974639769) := rfl
  have hBridge3 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt4 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge8 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge10 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge9.trans hBridge8
  have hInt11 : (905422517710976874975342882001088921079977639510136149021778974639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87592795745320659031139573283792001415168088812566444806647332962882875809157768713264391841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2234211193207744875950068668309548409522246999645696102250088089 : Int) * (1307298434432901401929 : Int) * (87592795745320659031139573283792001415168088812566444806647332962882875809157768713264391841 : Int) = (2920780795072949470746145671612888985330645791817090008572279844066906691091844523681 : Int) * 905422517710976874975342882001088921079977639510136149021778974639769 * 96742453420273191439689 := rfl
  have hBridge15 : (q11EdgeS004G027082P03LogP3 * (q11EdgeS004G027082P03LogY ^ 2)) = N3.frac (2920780795072949470746145671612888985330645791817090008572279844066906691091844523681) (87592795745320659031139573283792001415168088812566444806647332962882875809157768713264391841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87592795745320659031139573283792001415168088812566444806647332962882875809157768713264391841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87592795745320659031139573283792001415168088812566444806647332962882875809157768713264391841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2920780795072949470746145671612888985330645791817090008572279844066906691091844523681 : Int) * 87592795745320659031139573283792001415168088812566444806647332962882875809157768713264391841 = (2920780795072949470746145671612888985330645791817090008572279844066906691091844523681 : Int) * 87592795745320659031139573283792001415168088812566444806647332962882875809157768713264391841 := rfl
  have hBridge19 : (q11EdgeS004G027082P03LogP3 * (q11EdgeS004G027082P03LogY ^ 2)) = q11EdgeS004G027082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P03LogY ^ 2) 3 q11EdgeS004G027082P03LogP3 q11EdgeS004G027082P03LogP4 q11EdgeS004G027082P03LogP3_exact hBridge19
theorem q11EdgeS004G027082P03LogP5_exact : (q11EdgeS004G027082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P03LogP5 := by
  have hBridge1 : q11EdgeS004G027082P03LogP5 = N3.frac (3818332160720551859781944129746393059653077116186650661528130557010549880712763515427737245554006139580649) (8473941962343187641259771162551595437783173171655964892946716157060627544012512368016302165467886126457941815177449) := rfl
  have hBridge2 : q11EdgeS004G027082P03LogP4 = N3.frac (2920780795072949470746145671612888985330645791817090008572279844066906691091844523681) (87592795745320659031139573283792001415168088812566444806647332962882875809157768713264391841) := rfl
  have hBridge3 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt4 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge8 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge10 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge9.trans hBridge8
  have hInt11 : (87592795745320659031139573283792001415168088812566444806647332962882875809157768713264391841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8473941962343187641259771162551595437783173171655964892946716157060627544012512368016302165467886126457941815177449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2920780795072949470746145671612888985330645791817090008572279844066906691091844523681 : Int) * (1307298434432901401929 : Int) * (8473941962343187641259771162551595437783173171655964892946716157060627544012512368016302165467886126457941815177449 : Int) = (3818332160720551859781944129746393059653077116186650661528130557010549880712763515427737245554006139580649 : Int) * 87592795745320659031139573283792001415168088812566444806647332962882875809157768713264391841 * 96742453420273191439689 := rfl
  have hBridge15 : (q11EdgeS004G027082P03LogP4 * (q11EdgeS004G027082P03LogY ^ 2)) = N3.frac (3818332160720551859781944129746393059653077116186650661528130557010549880712763515427737245554006139580649) (8473941962343187641259771162551595437783173171655964892946716157060627544012512368016302165467886126457941815177449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8473941962343187641259771162551595437783173171655964892946716157060627544012512368016302165467886126457941815177449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8473941962343187641259771162551595437783173171655964892946716157060627544012512368016302165467886126457941815177449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3818332160720551859781944129746393059653077116186650661528130557010549880712763515427737245554006139580649 : Int) * 8473941962343187641259771162551595437783173171655964892946716157060627544012512368016302165467886126457941815177449 = (3818332160720551859781944129746393059653077116186650661528130557010549880712763515427737245554006139580649 : Int) * 8473941962343187641259771162551595437783173171655964892946716157060627544012512368016302165467886126457941815177449 := rfl
  have hBridge19 : (q11EdgeS004G027082P03LogP4 * (q11EdgeS004G027082P03LogY ^ 2)) = q11EdgeS004G027082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P03LogY ^ 2) 4 q11EdgeS004G027082P03LogP4 q11EdgeS004G027082P03LogP5 q11EdgeS004G027082P03LogP4_exact hBridge19
theorem q11EdgeS004G027082P03LogP6_exact : (q11EdgeS004G027082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P03LogP6 := by
  have hBridge1 : q11EdgeS004G027082P03LogP6 = N3.frac (4991699655854775103315237789195104310041301724026937271496738613937942564135093250134754784868735562392746034510402208259671921) (819789935578084232843426647068624198927959294219112717226436467743707718441111707941197596509070398280327885755057163555521701243316373361) := rfl
  have hBridge2 : q11EdgeS004G027082P03LogP5 = N3.frac (3818332160720551859781944129746393059653077116186650661528130557010549880712763515427737245554006139580649) (8473941962343187641259771162551595437783173171655964892946716157060627544012512368016302165467886126457941815177449) := rfl
  have hBridge3 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hInt4 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge8 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge10 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge9.trans hBridge8
  have hInt11 : (8473941962343187641259771162551595437783173171655964892946716157060627544012512368016302165467886126457941815177449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (819789935578084232843426647068624198927959294219112717226436467743707718441111707941197596509070398280327885755057163555521701243316373361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3818332160720551859781944129746393059653077116186650661528130557010549880712763515427737245554006139580649 : Int) * (1307298434432901401929 : Int) * (819789935578084232843426647068624198927959294219112717226436467743707718441111707941197596509070398280327885755057163555521701243316373361 : Int) = (4991699655854775103315237789195104310041301724026937271496738613937942564135093250134754784868735562392746034510402208259671921 : Int) * 8473941962343187641259771162551595437783173171655964892946716157060627544012512368016302165467886126457941815177449 * 96742453420273191439689 := rfl
  have hBridge15 : (q11EdgeS004G027082P03LogP5 * (q11EdgeS004G027082P03LogY ^ 2)) = N3.frac (4991699655854775103315237789195104310041301724026937271496738613937942564135093250134754784868735562392746034510402208259671921) (819789935578084232843426647068624198927959294219112717226436467743707718441111707941197596509070398280327885755057163555521701243316373361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (819789935578084232843426647068624198927959294219112717226436467743707718441111707941197596509070398280327885755057163555521701243316373361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (819789935578084232843426647068624198927959294219112717226436467743707718441111707941197596509070398280327885755057163555521701243316373361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4991699655854775103315237789195104310041301724026937271496738613937942564135093250134754784868735562392746034510402208259671921 : Int) * 819789935578084232843426647068624198927959294219112717226436467743707718441111707941197596509070398280327885755057163555521701243316373361 = (4991699655854775103315237789195104310041301724026937271496738613937942564135093250134754784868735562392746034510402208259671921 : Int) * 819789935578084232843426647068624198927959294219112717226436467743707718441111707941197596509070398280327885755057163555521701243316373361 := rfl
  have hBridge19 : (q11EdgeS004G027082P03LogP5 * (q11EdgeS004G027082P03LogY ^ 2)) = q11EdgeS004G027082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P03LogY ^ 2) 5 q11EdgeS004G027082P03LogP5 q11EdgeS004G027082P03LogP6 q11EdgeS004G027082P03LogP5_exact hBridge19
def q11EdgeS004G027082P03LogPositive : QI := ⟨((509456196141 : Rat) / 549755813888), ((1018912392287 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082P03LogPositive_exact : logPos q11EdgeS004G027082P03LogArgument q11EdgeS004G027082P03LogK = q11EdgeS004G027082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082P03LogArgument q11EdgeS004G027082P03LogK q11EdgeS004G027082P03LogDown q11EdgeS004G027082P03LogUp q11EdgeS004G027082P03LogY q11EdgeS004G027082P03LogH0 q11EdgeS004G027082P03LogP6 q11EdgeS004G027082P03LogPositive
    q11EdgeS004G027082P03LogDown_exact q11EdgeS004G027082P03LogUp_exact q11EdgeS004G027082P03LogY_exact q11EdgeS004G027082P03LogH0_exact q11EdgeS004G027082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P03LogDown = N3.frac (173595535645) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G027082P03LogUp = N3.frac (1388764285161) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082P03LogY = N3.frac (36156582173) (311034489117) := rfl
  have hBridge7 : q11EdgeS004G027082P03LogH0 = N3.frac (1092427802476015008468043230868900194419496198648474640968104671318236612415908633089334976951942473056516518022026916) (1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955) := rfl
  have hBridge8 : q11EdgeS004G027082P03LogP6 = N3.frac (4991699655854775103315237789195104310041301724026937271496738613937942564135093250134754784868735562392746034510402208259671921) (819789935578084232843426647068624198927959294219112717226436467743707718441111707941197596509070398280327885755057163555521701243316373361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (173595535645 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173595535644 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (311034489117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311034489116 rfl
  have hInt15 : (0 : Int) * 311034489117 ≤ (36156582173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36156582173 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G027082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36156582173 : Int) * (1092427802476015008468043230868900194419496198648474640968104671318236612415908633089334976951942473056516518022026916 : Int) * (338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735 : Int) = (39498455608293849515256095921427800069664190339694704897269948820582978310272952544754646944085969099036777956995251612371768468 : Int) * 311034489117 * 1087489218500709080628337299194121414515507223695848827928161906822780534814939087228758777901712052895435866281105955 := rfl
  have hBridge21 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogH0) = N3.frac (39498455608293849515256095921427800069664190339694704897269948820582978310272952544754646944085969099036777956995251612371768468) (338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (39498455608293849515256095921427800069664190339694704897269948820582978310272952544754646944085969099036777956995251612371768468 : Int) * (338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735 : Int) = (78996911216587699030512191842855600139328380679389409794539897641165956620545905089509293888171938198073555913990503224743536936 : Int) * 1 * 338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogH0)) = N3.frac (78996911216587699030512191842855600139328380679389409794539897641165956620545905089509293888171938198073555913990503224743536936) (338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (819789935578084232843426647068624198927959294219112717226436467743707718441111707941197596509070398280327885755057163555521701243316373361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (254982943795787771424048079422653793353621198164813615459562351951122179896700859729017706307347013985709499297072946665622803610621611899139863212237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36156582173 : Int) * (4991699655854775103315237789195104310041301724026937271496738613937942564135093250134754784868735562392746034510402208259671921 : Int) * (254982943795787771424048079422653793353621198164813615459562351951122179896700859729017706307347013985709499297072946665622803610621611899139863212237 : Int) = (180482798789848996577451959848067640515314794808666525922388240396349343442704821771514904702311374380260690495895251266221487133657264333 : Int) * 311034489117 * 819789935578084232843426647068624198927959294219112717226436467743707718441111707941197596509070398280327885755057163555521701243316373361 := rfl
  have hBridge31 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogP6) = N3.frac (180482798789848996577451959848067640515314794808666525922388240396349343442704821771514904702311374380260690495895251266221487133657264333) (254982943795787771424048079422653793353621198164813615459562351951122179896700859729017706307347013985709499297072946665622803610621611899139863212237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (311034489117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (36156582173 : Int) * (36156582173 : Int) * (96742453420273191439689 : Int) = (1307298434432901401929 : Int) * 311034489117 * 311034489117 := rfl
  have hBridge36 : (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) = N3.frac (1307298434432901401929) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G027082P03LogY ^ 2) = (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogY) := pow_two q11EdgeS004G027082P03LogY
  have hBridge38 : (q11EdgeS004G027082P03LogY ^ 2) = N3.frac (1307298434432901401929) (96742453420273191439689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 96742453420273191439689 - (1307298434432901401929 : Int) * 1) * (96742453420273191439689 : Int) = (95435154985840290037760 : Int) * 1 * 96742453420273191439689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G027082P03LogY ^ 2)) = N3.frac (95435154985840290037760) (96742453420273191439689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (254982943795787771424048079422653793353621198164813615459562351951122179896700859729017706307347013985709499297072946665622803610621611899139863212237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (96742453420273191439689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (251537312726424464322757992741939382851004162182905621148491372411356951793825270174202374336606888765335574336453945183798873102645941493259388846080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (95435154985840290037760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (180482798789848996577451959848067640515314794808666525922388240396349343442704821771514904702311374380260690495895251266221487133657264333 : Int) * 96742453420273191439689 * (251537312726424464322757992741939382851004162182905621148491372411356951793825270174202374336606888765335574336453945183798873102645941493259388846080 : Int) = (180482798789848996577451959848067640515314794808666525922388240396349343442704821771514904702311374380260690495895251266221487133657264333 : Int) * 254982943795787771424048079422653793353621198164813615459562351951122179896700859729017706307347013985709499297072946665622803610621611899139863212237 * (95435154985840290037760 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogP6) / ((1 : Rat) - (q11EdgeS004G027082P03LogY ^ 2))) = N3.frac (180482798789848996577451959848067640515314794808666525922388240396349343442704821771514904702311374380260690495895251266221487133657264333) (251537312726424464322757992741939382851004162182905621148491372411356951793825270174202374336606888765335574336453945183798873102645941493259388846080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (251537312726424464322757992741939382851004162182905621148491372411356951793825270174202374336606888765335574336453945183798873102645941493259388846080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (125768656363212232161378996370969691425502081091452810574245686205678475896912635087101187168303444382667787168226972591899436551322970746629694423040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (180482798789848996577451959848067640515314794808666525922388240396349343442704821771514904702311374380260690495895251266221487133657264333 : Int) * (125768656363212232161378996370969691425502081091452810574245686205678475896912635087101187168303444382667787168226972591899436551322970746629694423040 : Int) = (180482798789848996577451959848067640515314794808666525922388240396349343442704821771514904702311374380260690495895251266221487133657264333 : Int) * 1 * 251537312726424464322757992741939382851004162182905621148491372411356951793825270174202374336606888765335574336453945183798873102645941493259388846080 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogP6) / ((1 : Rat) - (q11EdgeS004G027082P03LogY ^ 2)))) = N3.frac (180482798789848996577451959848067640515314794808666525922388240396349343442704821771514904702311374380260690495895251266221487133657264333) (125768656363212232161378996370969691425502081091452810574245686205678475896912635087101187168303444382667787168226972591899436551322970746629694423040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G027082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G027082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G027082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G027082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1388764285161 : Int) * 137438953472 - (173595535645 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G027082P03LogUp - q11EdgeS004G027082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1388764285160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (173595535645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1388764285160 : Int) = (1 : Int) * 1099511627776 * (173595535645 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G027082P03LogUp - q11EdgeS004G027082P03LogDown) / q11EdgeS004G027082P03LogDown) = N3.frac (1) (1388764285160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (125768656363212232161378996370969691425502081091452810574245686205678475896912635087101187168303444382667787168226972591899436551322970746629694423040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (197636459999333507682166994297238086525788984572282988045243221180351890695148426565444722693048269744192236978642385501556257437793239744703805521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((78996911216587699030512191842855600139328380679389409794539897641165956620545905089509293888171938198073555913990503224743536936 : Int) * 125768656363212232161378996370969691425502081091452810574245686205678475896912635087101187168303444382667787168226972591899436551322970746629694423040 - (180482798789848996577451959848067640515314794808666525922388240396349343442704821771514904702311374380260690495895251266221487133657264333 : Int) * 338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735) * (197636459999333507682166994297238086525788984572282988045243221180351890695148426565444722693048269744192236978642385501556257437793239744703805521920 : Int) = (46157647746804418524333758419327336120327108606785596905127499049636494177040270404040187119226880584460578282591704341851958190650426485799767531783 : Int) * 338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735 * 125768656363212232161378996370969691425502081091452810574245686205678475896912635087101187168303444382667787168226972591899436551322970746629694423040 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogP6) / ((1 : Rat) - (q11EdgeS004G027082P03LogY ^ 2))))) = N3.frac (46157647746804418524333758419327336120327108606785596905127499049636494177040270404040187119226880584460578282591704341851958190650426485799767531783) (197636459999333507682166994297238086525788984572282988045243221180351890695148426565444722693048269744192236978642385501556257437793239744703805521920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G027082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (197636459999333507682166994297238086525788984572282988045243221180351890695148426565444722693048269744192236978642385501556257437793239744703805521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (18848081588681555526940059118007477428988359887340830616497346990618886060252039581818077344231440519732688615669477987437844985751461004705792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((46157647746804418524333758419327336120327108606785596905127499049636494177040270404040187119226880584460578282591704341851958190650426485799767531783 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 197636459999333507682166994297238086525788984572282988045243221180351890695148426565444722693048269744192236978642385501556257437793239744703805521920) * (18848081588681555526940059118007477428988359887340830616497346990618886060252039581818077344231440519732688615669477987437844985751461004705792000000000000000000000 : Int) = (17466430928343853950514172685470670862112578903801630758956793534087439165010886130862343886730570050248663295655974927374254552390170034784581520375186029013527639 : Int) * 197636459999333507682166994297238086525788984572282988045243221180351890695148426565444722693048269744192236978642385501556257437793239744703805521920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogP6) / ((1 : Rat) - (q11EdgeS004G027082P03LogY ^ 2))))) + ((q11EdgeS004G027082P03LogK : Rat) * L2.lo)) = N3.frac (17466430928343853950514172685470670862112578903801630758956793534087439165010886130862343886730570050248663295655974927374254552390170034784581520375186029013527639) (18848081588681555526940059118007477428988359887340830616497346990618886060252039581818077344231440519732688615669477987437844985751461004705792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (125768656363212232161378996370969691425502081091452810574245686205678475896912635087101187168303444382667787168226972591899436551322970746629694423040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1383455219995334553775168960080666605680522892005980916316702548262463234866038985958113058851337888209345658850496698510893802064552678212926638653440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((78996911216587699030512191842855600139328380679389409794539897641165956620545905089509293888171938198073555913990503224743536936 : Int) * 125768656363212232161378996370969691425502081091452810574245686205678475896912635087101187168303444382667787168226972591899436551322970746629694423040 + (180482798789848996577451959848067640515314794808666525922388240396349343442704821771514904702311374380260690495895251266221487133657264333 : Int) * 338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735) * (1383455219995334553775168960080666605680522892005980916316702548262463234866038985958113058851337888209345658850496698510893802064552678212926638653440 : Int) = (323103534231601551243712986859995295958947248338836103821683156917748000528001578384020815913561491994674898214507665583873402862409858117538832537807 : Int) * 338246653496613633595477653207999129973500177396361376788299080265484100303576611135671285794688277611973175289782117423171391735 * 125768656363212232161378996370969691425502081091452810574245686205678475896912635087101187168303444382667787168226972591899436551322970746629694423040 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogP6) / ((1 : Rat) - (q11EdgeS004G027082P03LogY ^ 2))))) = N3.frac (323103534231601551243712986859995295958947248338836103821683156917748000528001578384020815913561491994674898214507665583873402862409858117538832537807) (1383455219995334553775168960080666605680522892005980916316702548262463234866038985958113058851337888209345658850496698510893802064552678212926638653440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1383455219995334553775168960080666605680522892005980916316702548262463234866038985958113058851337888209345658850496698510893802064552678212926638653440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1388764285160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1383455219995334553775168960080666605680522892005980916316702548262463234866038985958113058851337888209345658850496698510893802064552678212926638653440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((323103534231601551243712986859995295958947248338836103821683156917748000528001578384020815913561491994674898214507665583873402862409858117538832537807 : Int) * 1388764285160 + (1 : Int) * 1383455219995334553775168960080666605680522892005980916316702548262463234866038985958113058851337888209345658850496698510893802064552678212926638653440) * (1383455219995334553775168960080666605680522892005980916316702548262463234866038985958113058851337888209345658850496698510893802064552678212926638653440 : Int) = (323103534232597728373826860873508646871423032852321340353272348147030248344143612584074652633555698343128239144467432737632641388557162977039150045391 : Int) * 1383455219995334553775168960080666605680522892005980916316702548262463234866038985958113058851337888209345658850496698510893802064552678212926638653440 * 1388764285160 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogP6) / ((1 : Rat) - (q11EdgeS004G027082P03LogY ^ 2))))) + ((q11EdgeS004G027082P03LogUp - q11EdgeS004G027082P03LogDown) / q11EdgeS004G027082P03LogDown)) = N3.frac (323103534232597728373826860873508646871423032852321340353272348147030248344143612584074652633555698343128239144467432737632641388557162977039150045391) (1383455219995334553775168960080666605680522892005980916316702548262463234866038985958113058851337888209345658850496698510893802064552678212926638653440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G027082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1383455219995334553775168960080666605680522892005980916316702548262463234866038985958113058851337888209345658850496698510893802064552678212926638653440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (131936571120770888688580413826052342002918519211385814315481428934332202421764277072726541409620083638128820309686345912064914900260227032940544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((323103534232597728373826860873508646871423032852321340353272348147030248344143612584074652633555698343128239144467432737632641388557162977039150045391 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1383455219995334553775168960080666605680522892005980916316702548262463234866038985958113058851337888209345658850496698510893802064552678212926638653440) * (131936571120770888688580413826052342002918519211385814315481428934332202421764277072726541409620083638128820309686345912064914900260227032940544000000000000000000000 : Int) = (122265016498880648489559025459958955810227166092795538220627964903595896979666735438624737097730748053410555810792923909580738412833206146483524874362919546826852767 : Int) * 1383455219995334553775168960080666605680522892005980916316702548262463234866038985958113058851337888209345658850496698510893802064552678212926638653440 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogP6) / ((1 : Rat) - (q11EdgeS004G027082P03LogY ^ 2))))) + ((q11EdgeS004G027082P03LogUp - q11EdgeS004G027082P03LogDown) / q11EdgeS004G027082P03LogDown)) + ((q11EdgeS004G027082P03LogK : Rat) * L2.hi)) = N3.frac (122265016498880648489559025459958955810227166092795538220627964903595896979666735438624737097730748053410555810792923909580738412833206146483524874362919546826852767) (131936571120770888688580413826052342002918519211385814315481428934332202421764277072726541409620083638128820309686345912064914900260227032940544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (18848081588681555526940059118007477428988359887340830616497346990618886060252039581818077344231440519732688615669477987437844985751461004705792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1018912392282 : Int) * 18848081588681555526940059118007477428988359887340830616497346990618886060252039581818077344231440519732688615669477987437844985751461004705792000000000000000000000 ≤ (17466430928343853950514172685470670862112578903801630758956793534087439165010886130862343886730570050248663295655974927374254552390170034784581520375186029013527639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10578796731531426412308811973486328742155019431633632600289371655106032324626219757249370049478709227271054907076626238394790625999982673192356999477337880856100864 rfl
  have hInt114 : (17466430928343853950514172685470670862112578903801630758956793534087439165010886130862343886730570050248663295655974927374254552390170034784581520375186029013527639 : Int) * 1099511627776 < ((1018912392282 : Int)+1) * 18848081588681555526940059118007477428988359887340830616497346990618886060252039581818077344231440519732688615669477987437844985751461004705792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8269284857150129114631247144521148686833340455707198016207975335512853735625819824568707294752731292461633708592851749043054359751478331513435000522662119143899135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogP6) / ((1 : Rat) - (q11EdgeS004G027082P03LogY ^ 2))))) + ((q11EdgeS004G027082P03LogK : Rat) * L2.lo))) = N3.frac (1018912392282) 1099511627776 := root129_rdn_cert (1018912392282 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (131936571120770888688580413826052342002918519211385814315481428934332202421764277072726541409620083638128820309686345912064914900260227032940544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1018912392287 : Int)-1) * 131936571120770888688580413826052342002918519211385814315481428934332202421764277072726541409620083638128820309686345912064914900260227032940544000000000000000000000 < (122265016498880648489559025459958955810227166092795538220627964903595896979666735438624737097730748053410555810792923909580738412833206146483524874362919546826852767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67111884513833123124836551405375135419365901801308030772799636421131951175088516783146713854340981560285145513848502839134168034131320734715977907321141471259656191 rfl
  have hInt118 : (122265016498880648489559025459958955810227166092795538220627964903595896979666735438624737097730748053410555810792923909580738412833206146483524874362919546826852767 : Int) * 1099511627776 ≤ (1018912392287 : Int) * 131936571120770888688580413826052342002918519211385814315481428934332202421764277072726541409620083638128820309686345912064914900260227032940544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64824686606937765563743862420677206583552617410077783542681792513200251246675760289579827555279102077843674795837843072930746866128906298224566092678858528740343808 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogP6) / ((1 : Rat) - (q11EdgeS004G027082P03LogY ^ 2))))) + ((q11EdgeS004G027082P03LogUp - q11EdgeS004G027082P03LogDown) / q11EdgeS004G027082P03LogDown)) + ((q11EdgeS004G027082P03LogK : Rat) * L2.hi))) = N3.frac (1018912392287) 1099511627776 := root129_rup_cert (1018912392287 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G027082P03LogPositive.lo = N3.frac (509456196141) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G027082P03LogPositive.hi = N3.frac (1018912392287) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1018912392282 : Int) * 549755813888 = (509456196141 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogP6) / ((1 : Rat) - (q11EdgeS004G027082P03LogY ^ 2))))) + ((q11EdgeS004G027082P03LogK : Rat) * L2.lo))) = q11EdgeS004G027082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1018912392287 : Int) * 1099511627776 = (1018912392287 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P03LogY * q11EdgeS004G027082P03LogP6) / ((1 : Rat) - (q11EdgeS004G027082P03LogY ^ 2))))) + ((q11EdgeS004G027082P03LogUp - q11EdgeS004G027082P03LogDown) / q11EdgeS004G027082P03LogDown)) + ((q11EdgeS004G027082P03LogK : Rat) * L2.hi))) = q11EdgeS004G027082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G027082P03LogValue : QI := ⟨((509456196141 : Rat) / 549755813888), ((1018912392287 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082P03LogValue_exact : logI q11EdgeS004G027082P03LogArgument = q11EdgeS004G027082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082P03LogArgument q11EdgeS004G027082P03LogK q11EdgeS004G027082P03LogPositive q11EdgeS004G027082P03LogValue q11EdgeS004G027082P03LogK_exact q11EdgeS004G027082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P03LogArgument = N3.frac (5842841515520743687033029528856397719112161) (2312945491979779371254145504406595626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2312945491979779371254145504406595626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2312945491979779371254145504406595626562499 rfl
  have hInt7 : (0 : Int) * 2312945491979779371254145504406595626562500 < (5842841515520743687033029528856397719112161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5842841515520743687033029528856397719112160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P03LogPositive.lo = N3.frac (509456196141) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G027082P03LogPositive.hi = N3.frac (1018912392287) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G027082P03LogValue.lo = N3.frac (509456196141) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G027082P03LogValue.hi = N3.frac (1018912392287) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (509456196141 : Int) * 549755813888 = (509456196141 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G027082P03LogPositive.lo = q11EdgeS004G027082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1018912392287 : Int) * 1099511627776 = (1018912392287 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G027082P03LogPositive.hi = q11EdgeS004G027082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082P03AtanMagnitude : Rat := ((2016797078233957471119 : Rat) / 1332430508787500000000)
def q11EdgeS004G027082P03AtanReduced : Rat := ((1332430508787500000000 : Rat) / 2016797078233957471119)
def q11EdgeS004G027082P03AtanRatio : Rat := ((-720669199551872413357 : Rat) / 12064479839298329884476)
def q11EdgeS004G027082P03AtanDown : Rat := ((-65679098913 : Rat) / 1099511627776)
def q11EdgeS004G027082P03AtanUp : Rat := ((-2052471841 : Rat) / 34359738368)
def q11EdgeS004G027082P03AtanIndex : Nat := 3
theorem q11EdgeS004G027082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082P03AtanArgument = q11EdgeS004G027082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082P03AtanArgument = N3.frac (2016797078233957471119) (1332430508787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1332430508787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1332430508787499999999 rfl
  have hInt5 : (0 : Int) * 1332430508787500000000 ≤ (2016797078233957471119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2016797078233957471119 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082P03AtanMagnitude = N3.frac (2016797078233957471119) (1332430508787500000000) := rfl
  have hInt8 : (1332430508787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1332430508787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2016797078233957471119 : Int) * 1332430508787500000000 = (2016797078233957471119 : Int) * 1332430508787500000000 := rfl
  have hBridge11 : q11EdgeS004G027082P03AtanArgument = q11EdgeS004G027082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082P03AtanMagnitude = q11EdgeS004G027082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G027082P03AtanMagnitude = N3.frac (2016797078233957471119) (1332430508787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1332430508787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1332430508787499999999 rfl
  have hInt5 : (1 : Int) * 1332430508787500000000 < (2016797078233957471119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 684366569446457471118 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1332430508787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2016797078233957471119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2016797078233957471119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1332430508787500000000 * (2016797078233957471119 : Int) = (1332430508787500000000 : Int) * 1 * (2016797078233957471119 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082P03AtanMagnitude) = N3.frac (1332430508787500000000) (2016797078233957471119) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082P03AtanReduced = N3.frac (1332430508787500000000) (2016797078233957471119) := rfl
  have hInt14 : (2016797078233957471119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2016797078233957471119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1332430508787500000000 : Int) * 2016797078233957471119 = (1332430508787500000000 : Int) * 2016797078233957471119 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082P03AtanMagnitude) = q11EdgeS004G027082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082P03AtanIndex_exact : atIdx q11EdgeS004G027082P03AtanReduced = q11EdgeS004G027082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G027082P03AtanReduced = N3.frac (1332430508787500000000) (2016797078233957471119) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2016797078233957471119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2016797078233957471118 rfl
  have hInt12 : (1 : Int) * 2016797078233957471119 ≤ (1332430508787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8642646992066042528881 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2016797078233957471119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2016797078233957471118 rfl
  have hInt24 : (3 : Int) * 2016797078233957471119 ≤ (1332430508787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4609052835598127586643 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (2016797078233957471119 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2016797078233957471118 rfl
  have hInt36 : (5 : Int) * 2016797078233957471119 ≤ (1332430508787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 575458679130212644405 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G027082P03AtanIndex]
theorem q11EdgeS004G027082P03AtanRatio_exact : (q11EdgeS004G027082P03AtanReduced - (q11EdgeS004G027082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082P03AtanReduced * ((q11EdgeS004G027082P03AtanIndex : Rat) / 4)) = q11EdgeS004G027082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G027082P03AtanReduced = N3.frac (1332430508787500000000) (2016797078233957471119) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G027082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G027082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G027082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2016797078233957471119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8067188312935829884476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1332430508787500000000 : Int) * 4 - (3 : Int) * 2016797078233957471119) * (8067188312935829884476 : Int) = (-720669199551872413357 : Int) * 2016797078233957471119 * 4 := rfl
  have hBridge16 : (q11EdgeS004G027082P03AtanReduced - ((q11EdgeS004G027082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-720669199551872413357) (8067188312935829884476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2016797078233957471119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (672265692744652490373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1332430508787500000000 : Int) * (3 : Int) * (672265692744652490373 : Int) = (333107627196875000000 : Int) * 2016797078233957471119 * 4 := rfl
  have hBridge22 : (q11EdgeS004G027082P03AtanReduced * ((q11EdgeS004G027082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (333107627196875000000) (672265692744652490373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (672265692744652490373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (672265692744652490373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 672265692744652490373 + (333107627196875000000 : Int) * 1) * (672265692744652490373 : Int) = (1005373319941527490373 : Int) * 1 * 672265692744652490373 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082P03AtanReduced * ((q11EdgeS004G027082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1005373319941527490373) (672265692744652490373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8067188312935829884476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (672265692744652490373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12064479839298329884476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1005373319941527490373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-720669199551872413357 : Int) * 672265692744652490373 * (12064479839298329884476 : Int) = (-720669199551872413357 : Int) * 8067188312935829884476 * (1005373319941527490373 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P03AtanReduced - ((q11EdgeS004G027082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P03AtanReduced * ((q11EdgeS004G027082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-720669199551872413357) (12064479839298329884476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082P03AtanRatio = N3.frac (-720669199551872413357) (12064479839298329884476) := rfl
  have hInt35 : (12064479839298329884476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12064479839298329884476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-720669199551872413357 : Int) * 12064479839298329884476 = (-720669199551872413357 : Int) * 12064479839298329884476 := rfl
  have hBridge38 : ((q11EdgeS004G027082P03AtanReduced - ((q11EdgeS004G027082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P03AtanReduced * ((q11EdgeS004G027082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082P03AtanDown_exact : rdn q11EdgeS004G027082P03AtanRatio = q11EdgeS004G027082P03AtanDown := by
  have hBridge1 : q11EdgeS004G027082P03AtanRatio = N3.frac (-720669199551872413357) (12064479839298329884476) := rfl
  have hInt2 : 0 < (12064479839298329884476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-65679098913 : Int) * 12064479839298329884476 ≤ (-720669199551872413357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11863146039378472570556 rfl
  have hInt4 : (-720669199551872413357 : Int) * 1099511627776 < ((-65679098913 : Int)+1) * 12064479839298329884476 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201333799919857313919 rfl
  have hBridge5 : (rdn q11EdgeS004G027082P03AtanRatio) = N3.frac (-65679098913) 1099511627776 := root129_rdn_cert (-65679098913 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-65679098913 : Int) * 1099511627776 = (-65679098913 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082P03AtanRatio) = q11EdgeS004G027082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082P03AtanUp_exact : rup q11EdgeS004G027082P03AtanRatio = q11EdgeS004G027082P03AtanUp := by
  have hBridge1 : q11EdgeS004G027082P03AtanRatio = N3.frac (-720669199551872413357) (12064479839298329884476) := rfl
  have hInt2 : 0 < (12064479839298329884476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-65679098912 : Int)-1) * 12064479839298329884476 < (-720669199551872413357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11863146039378472570555 rfl
  have hInt4 : (-720669199551872413357 : Int) * 1099511627776 ≤ (-65679098912 : Int) * 12064479839298329884476 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201333799919857313920 rfl
  have hBridge5 : (rup q11EdgeS004G027082P03AtanRatio) = N3.frac (-65679098912) 1099511627776 := root129_rup_cert (-65679098912 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P03AtanUp = N3.frac (-2052471841) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-65679098912 : Int) * 34359738368 = (-2052471841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082P03AtanRatio) = q11EdgeS004G027082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082P03AtanH0 : Rat := ((992986251910603514032198032229074469036290135283256233791939088973403032777873546584401897602935821233144077865064827568157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G027082P03AtanH1 : Rat := ((820598865080802292977218793904598629088789911489087272571347008152752540041907274952389931136153961 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G027082P03AtanH2 : Rat := ((135701433595883257138628826265474048354181913237764829497963089310618118557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G027082P03AtanH3 : Rat := ((16032031076716474042028756695345947972046069373831 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G027082P03AtanH4 : Rat := ((13259360319454708181733815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G027082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P03AtanP1 : Rat := ((4313744034023637781569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G027082P03AtanP2 : Rat := ((18608387591074527834441096563409503756101761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G027082P03AtanP3 : Rat := ((80271820953797237096416329807775978762547273018329292477454243009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G027082P03AtanP4 : Rat := ((346272088739656468940201161820070788192129873969461433429703195436956336559438987301121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G027082P03AtanP5 : Rat := ((1493729156949596776097368448682105252007500745360339387016239946046887378602016109250994943029120463026838849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G027082P03AtanP6 : Rat := ((6443565239238481175130878035538282889073082853414738212324954520998239548214694920541109105429532544308589615464393423297225374081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G027082P03AtanH6_exact : hsum (-q11EdgeS004G027082P03AtanDown ^ 2) 6 0 = q11EdgeS004G027082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge8 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (-4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082P03AtanH5_exact : hsum (-q11EdgeS004G027082P03AtanDown ^ 2) 5 1 = q11EdgeS004G027082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge8 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (-4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4313744034023637781569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH6)) = q11EdgeS004G027082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P03AtanDown ^ 2) 5 0 q11EdgeS004G027082P03AtanH6 q11EdgeS004G027082P03AtanH5 q11EdgeS004G027082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7bcd3cffaaf20339 : q11EdgeS004G027082P03AtanH4 = N3.frac (13259360319454708181733815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanH4_exact : hsum (-q11EdgeS004G027082P03AtanDown ^ 2) 4 2 = q11EdgeS004G027082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge8 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (-4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P03AtanH4 = N3.frac (13259360319454708181733815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7bcd3cffaaf20339
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4313744034023637781569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4313744034023637781569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH5) = N3.frac (-4313744034023637781569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4313744034023637781569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13259360319454708181733815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH5)) = N3.frac (13259360319454708181733815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13259360319454708181733815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13259360319454708181733815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH5)) = q11EdgeS004G027082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P03AtanDown ^ 2) 4 1 q11EdgeS004G027082P03AtanH5 q11EdgeS004G027082P03AtanH4 q11EdgeS004G027082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c3b7e5ff2ef6c479 : q11EdgeS004G027082P03AtanH3 = N3.frac (16032031076716474042028756695345947972046069373831) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanH3_exact : hsum (-q11EdgeS004G027082P03AtanDown ^ 2) 3 3 = q11EdgeS004G027082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge8 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (-4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P03AtanH3 = N3.frac (16032031076716474042028756695345947972046069373831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c3b7e5ff2ef6c479
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P03AtanH4 = N3.frac (13259360319454708181733815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7bcd3cffaaf20339
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4313744034023637781569 : Int) * (13259360319454708181733815 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6355276274779722601682352076166463452741228415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH4) = N3.frac (-6355276274779722601682352076166463452741228415) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6355276274779722601682352076166463452741228415 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16032031076716474042028756695345947972046069373831 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH4)) = N3.frac (16032031076716474042028756695345947972046069373831) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16032031076716474042028756695345947972046069373831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16032031076716474042028756695345947972046069373831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH4)) = q11EdgeS004G027082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P03AtanDown ^ 2) 3 2 q11EdgeS004G027082P03AtanH4 q11EdgeS004G027082P03AtanH3 q11EdgeS004G027082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1dc7e196c8a425e0 : q11EdgeS004G027082P03AtanH2 = N3.frac (135701433595883257138628826265474048354181913237764829497963089310618118557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanH2_exact : hsum (-q11EdgeS004G027082P03AtanDown ^ 2) 2 4 = q11EdgeS004G027082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge8 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (-4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P03AtanH2 = N3.frac (135701433595883257138628826265474048354181913237764829497963089310618118557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1dc7e196c8a425e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P03AtanH3 = N3.frac (16032031076716474042028756695345947972046069373831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c3b7e5ff2ef6c479
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4313744034023637781569 : Int) * (16032031076716474042028756695345947972046069373831 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-69158078410467247857016258346135472906869364331566055480117637782720839 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH3) = N3.frac (-69158078410467247857016258346135472906869364331566055480117637782720839) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-69158078410467247857016258346135472906869364331566055480117637782720839 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135701433595883257138628826265474048354181913237764829497963089310618118557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH3)) = N3.frac (135701433595883257138628826265474048354181913237764829497963089310618118557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135701433595883257138628826265474048354181913237764829497963089310618118557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135701433595883257138628826265474048354181913237764829497963089310618118557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH3)) = q11EdgeS004G027082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P03AtanDown ^ 2) 2 3 q11EdgeS004G027082P03AtanH3 q11EdgeS004G027082P03AtanH2 q11EdgeS004G027082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c8f6ce147b9ee4b5 : q11EdgeS004G027082P03AtanH1 = N3.frac (820598865080802292977218793904598629088789911489087272571347008152752540041907274952389931136153961) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanH1_exact : hsum (-q11EdgeS004G027082P03AtanDown ^ 2) 1 5 = q11EdgeS004G027082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge8 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (-4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P03AtanH1 = N3.frac (820598865080802292977218793904598629088789911489087272571347008152752540041907274952389931136153961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8f6ce147b9ee4b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P03AtanH2 = N3.frac (135701433595883257138628826265474048354181913237764829497963089310618118557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1dc7e196c8a425e0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4313744034023637781569 : Int) * (135701433595883257138628826265474048354181913237764829497963089310618118557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-585381249582696248288187656892978344417109872741347952754670286267351461213112268816824111475933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH2) = N3.frac (-585381249582696248288187656892978344417109872741347952754670286267351461213112268816824111475933) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-585381249582696248288187656892978344417109872741347952754670286267351461213112268816824111475933 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820598865080802292977218793904598629088789911489087272571347008152752540041907274952389931136153961 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH2)) = N3.frac (820598865080802292977218793904598629088789911489087272571347008152752540041907274952389931136153961) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820598865080802292977218793904598629088789911489087272571347008152752540041907274952389931136153961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820598865080802292977218793904598629088789911489087272571347008152752540041907274952389931136153961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH2)) = q11EdgeS004G027082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P03AtanDown ^ 2) 1 4 q11EdgeS004G027082P03AtanH2 q11EdgeS004G027082P03AtanH1 q11EdgeS004G027082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_921947728ee5b4b8 : q11EdgeS004G027082P03AtanH0 = N3.frac (992986251910603514032198032229074469036290135283256233791939088973403032777873546584401897602935821233144077865064827568157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanH0_exact : hsum (-q11EdgeS004G027082P03AtanDown ^ 2) 0 6 = q11EdgeS004G027082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge8 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (-4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P03AtanH0 = N3.frac (992986251910603514032198032229074469036290135283256233791939088973403032777873546584401897602935821233144077865064827568157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_921947728ee5b4b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P03AtanH1 = N3.frac (820598865080802292977218793904598629088789911489087272571347008152752540041907274952389931136153961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8f6ce147b9ee4b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4313744034023637781569 : Int) * (820598865080802292977218793904598629088789911489087272571347008152752540041907274952389931136153961 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1179951152856292985330848992085102580646594955994818647864763294746301698610313348011563409917243869678643344442957381603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH1) = N3.frac (-1179951152856292985330848992085102580646594955994818647864763294746301698610313348011563409917243869678643344442957381603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1179951152856292985330848992085102580646594955994818647864763294746301698610313348011563409917243869678643344442957381603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992986251910603514032198032229074469036290135283256233791939088973403032777873546584401897602935821233144077865064827568157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH1)) = N3.frac (992986251910603514032198032229074469036290135283256233791939088973403032777873546584401897602935821233144077865064827568157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992986251910603514032198032229074469036290135283256233791939088973403032777873546584401897602935821233144077865064827568157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992986251910603514032198032229074469036290135283256233791939088973403032777873546584401897602935821233144077865064827568157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P03AtanDown ^ 2)) * q11EdgeS004G027082P03AtanH1)) = q11EdgeS004G027082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P03AtanDown ^ 2) 0 5 q11EdgeS004G027082P03AtanH1 q11EdgeS004G027082P03AtanH0 q11EdgeS004G027082P03AtanH1_exact hBridge33
theorem q11EdgeS004G027082P03AtanP0_exact : (q11EdgeS004G027082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G027082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1345a4c06a5050f3 : q11EdgeS004G027082P03AtanP1 = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanP1_exact : (q11EdgeS004G027082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G027082P03AtanP1 = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1345a4c06a5050f3
  have hBridge2 : q11EdgeS004G027082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge10 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4313744034023637781569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P03AtanP0 * (q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4313744034023637781569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4313744034023637781569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P03AtanP0 * (q11EdgeS004G027082P03AtanDown ^ 2)) = q11EdgeS004G027082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P03AtanDown ^ 2) 0 q11EdgeS004G027082P03AtanP0 q11EdgeS004G027082P03AtanP1 q11EdgeS004G027082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cc7f04be838326bc : q11EdgeS004G027082P03AtanP2 = N3.frac (18608387591074527834441096563409503756101761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanP2_exact : (q11EdgeS004G027082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G027082P03AtanP2 = N3.frac (18608387591074527834441096563409503756101761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc7f04be838326bc
  have hBridge2 : q11EdgeS004G027082P03AtanP1 = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1345a4c06a5050f3
  have hBridge3 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge10 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4313744034023637781569 : Int) * (4313744034023637781569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18608387591074527834441096563409503756101761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P03AtanP1 * (q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (18608387591074527834441096563409503756101761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18608387591074527834441096563409503756101761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18608387591074527834441096563409503756101761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P03AtanP1 * (q11EdgeS004G027082P03AtanDown ^ 2)) = q11EdgeS004G027082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P03AtanDown ^ 2) 1 q11EdgeS004G027082P03AtanP1 q11EdgeS004G027082P03AtanP2 q11EdgeS004G027082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cb8c7d954b611ed1 : q11EdgeS004G027082P03AtanP3 = N3.frac (80271820953797237096416329807775978762547273018329292477454243009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanP3_exact : (q11EdgeS004G027082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G027082P03AtanP3 = N3.frac (80271820953797237096416329807775978762547273018329292477454243009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb8c7d954b611ed1
  have hBridge2 : q11EdgeS004G027082P03AtanP2 = N3.frac (18608387591074527834441096563409503756101761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc7f04be838326bc
  have hBridge3 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge10 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18608387591074527834441096563409503756101761 : Int) * (4313744034023637781569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (80271820953797237096416329807775978762547273018329292477454243009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P03AtanP2 * (q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (80271820953797237096416329807775978762547273018329292477454243009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80271820953797237096416329807775978762547273018329292477454243009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (80271820953797237096416329807775978762547273018329292477454243009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P03AtanP2 * (q11EdgeS004G027082P03AtanDown ^ 2)) = q11EdgeS004G027082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P03AtanDown ^ 2) 2 q11EdgeS004G027082P03AtanP2 q11EdgeS004G027082P03AtanP3 q11EdgeS004G027082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_89edcd179d3528a5 : q11EdgeS004G027082P03AtanP4 = N3.frac (346272088739656468940201161820070788192129873969461433429703195436956336559438987301121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanP4_exact : (q11EdgeS004G027082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G027082P03AtanP4 = N3.frac (346272088739656468940201161820070788192129873969461433429703195436956336559438987301121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_89edcd179d3528a5
  have hBridge2 : q11EdgeS004G027082P03AtanP3 = N3.frac (80271820953797237096416329807775978762547273018329292477454243009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb8c7d954b611ed1
  have hBridge3 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge10 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80271820953797237096416329807775978762547273018329292477454243009 : Int) * (4313744034023637781569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (346272088739656468940201161820070788192129873969461433429703195436956336559438987301121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P03AtanP3 * (q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (346272088739656468940201161820070788192129873969461433429703195436956336559438987301121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (346272088739656468940201161820070788192129873969461433429703195436956336559438987301121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (346272088739656468940201161820070788192129873969461433429703195436956336559438987301121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P03AtanP3 * (q11EdgeS004G027082P03AtanDown ^ 2)) = q11EdgeS004G027082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P03AtanDown ^ 2) 3 q11EdgeS004G027082P03AtanP3 q11EdgeS004G027082P03AtanP4 q11EdgeS004G027082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_360073621cb33f8d : q11EdgeS004G027082P03AtanP5 = N3.frac (1493729156949596776097368448682105252007500745360339387016239946046887378602016109250994943029120463026838849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanP5_exact : (q11EdgeS004G027082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G027082P03AtanP5 = N3.frac (1493729156949596776097368448682105252007500745360339387016239946046887378602016109250994943029120463026838849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_360073621cb33f8d
  have hBridge2 : q11EdgeS004G027082P03AtanP4 = N3.frac (346272088739656468940201161820070788192129873969461433429703195436956336559438987301121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_89edcd179d3528a5
  have hBridge3 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge10 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (346272088739656468940201161820070788192129873969461433429703195436956336559438987301121 : Int) * (4313744034023637781569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1493729156949596776097368448682105252007500745360339387016239946046887378602016109250994943029120463026838849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P03AtanP4 * (q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (1493729156949596776097368448682105252007500745360339387016239946046887378602016109250994943029120463026838849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1493729156949596776097368448682105252007500745360339387016239946046887378602016109250994943029120463026838849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1493729156949596776097368448682105252007500745360339387016239946046887378602016109250994943029120463026838849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P03AtanP4 * (q11EdgeS004G027082P03AtanDown ^ 2)) = q11EdgeS004G027082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P03AtanDown ^ 2) 4 q11EdgeS004G027082P03AtanP4 q11EdgeS004G027082P03AtanP5 q11EdgeS004G027082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c68d8e1e9b675b25 : q11EdgeS004G027082P03AtanP6 = N3.frac (6443565239238481175130878035538282889073082853414738212324954520998239548214694920541109105429532544308589615464393423297225374081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanP6_exact : (q11EdgeS004G027082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G027082P03AtanP6 = N3.frac (6443565239238481175130878035538282889073082853414738212324954520998239548214694920541109105429532544308589615464393423297225374081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c68d8e1e9b675b25
  have hBridge2 : q11EdgeS004G027082P03AtanP5 = N3.frac (1493729156949596776097368448682105252007500745360339387016239946046887378602016109250994943029120463026838849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_360073621cb33f8d
  have hBridge3 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65679098913 : Int) * (-65679098913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4313744034023637781569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P03AtanDown ^ 2) = (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanDown) := pow_two q11EdgeS004G027082P03AtanDown
  have hBridge10 : (q11EdgeS004G027082P03AtanDown ^ 2) = N3.frac (4313744034023637781569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1493729156949596776097368448682105252007500745360339387016239946046887378602016109250994943029120463026838849 : Int) * (4313744034023637781569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6443565239238481175130878035538282889073082853414738212324954520998239548214694920541109105429532544308589615464393423297225374081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P03AtanP5 * (q11EdgeS004G027082P03AtanDown ^ 2)) = N3.frac (6443565239238481175130878035538282889073082853414738212324954520998239548214694920541109105429532544308589615464393423297225374081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6443565239238481175130878035538282889073082853414738212324954520998239548214694920541109105429532544308589615464393423297225374081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6443565239238481175130878035538282889073082853414738212324954520998239548214694920541109105429532544308589615464393423297225374081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P03AtanP5 * (q11EdgeS004G027082P03AtanDown ^ 2)) = q11EdgeS004G027082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P03AtanDown ^ 2) 5 q11EdgeS004G027082P03AtanP5 q11EdgeS004G027082P03AtanP6 q11EdgeS004G027082P03AtanP5_exact hBridge19
def q11EdgeS004G027082P03AtanSeries : QI := ⟨((-1024975363897279083097525512719657046309432061923489573636759486238918767663985524955321134052143375585879831453049356128321869249933073234637217667695028494113 : Rat) / (5005 * 2 ^ 520)), ((-1024975363881654405733373772360802451246068317736549316335781281870298125426618103592696901856178453859648132099360159010821565902233195836801543905779431219423 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G027082P03AtanShifted : QI := ⟨((956519190140394100423470788608082540031884811360832608864936978977252752952074070215052058377698245194457276701834868937902217528331266351315241803828019382138556481868543151 : Rat) / (477313995361328125 * 2 ^ 520)), ((956519190141884185775541682515947248538955920268211896949653295792364796716605879656545670096106596710863183842036865468561987289126579065422142165545709676006713535415307089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G027082P03AtanPositive : QI := ⟨((1616966696353726584221454831691319246675425503502002165037878073837925998192805415077743879648325331232100907935502367243685703317510320424256054720967061895491610879267583151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1616966696355216669581717385595444050212204619625692520001016537373260811593019161167898066192236380822102198481749938927615567005334852216063521267190830385475722573106760529 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G027082P03AtanValue : QI := ⟨((271293255149 : Rat) / 274877906944), ((542586510299 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_dbd9395a1ebab0f8 : q11EdgeS004G027082P03AtanSeries.lo = N3.frac (-1024975363897279083097525512719657046309432061923489573636759486238918767663985524955321134052143375585879831453049356128321869249933073234637217667695028494113) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e17579ee36084fd : q11EdgeS004G027082P03AtanSeries.hi = N3.frac (-1024975363881654405733373772360802451246068317736549316335781281870298125426618103592696901856178453859648132099360159010821565902233195836801543905779431219423) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanSeries_exact : atser q11EdgeS004G027082P03AtanRatio = q11EdgeS004G027082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082P03AtanRatio q11EdgeS004G027082P03AtanDown q11EdgeS004G027082P03AtanUp q11EdgeS004G027082P03AtanH0 q11EdgeS004G027082P03AtanP6 q11EdgeS004G027082P03AtanSeries
    q11EdgeS004G027082P03AtanDown_exact q11EdgeS004G027082P03AtanUp_exact q11EdgeS004G027082P03AtanH0_exact q11EdgeS004G027082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P03AtanDown = N3.frac (-65679098913) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082P03AtanUp = N3.frac (-2052471841) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G027082P03AtanH0 = N3.frac (992986251910603514032198032229074469036290135283256233791939088973403032777873546584401897602935821233144077865064827568157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_921947728ee5b4b8
  have hBridge7 : q11EdgeS004G027082P03AtanP6 = N3.frac (6443565239238481175130878035538282889073082853414738212324954520998239548214694920541109105429532544308589615464393423297225374081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c68d8e1e9b675b25
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-65679098913 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65679098912 rfl
  have hBridge11 : q11EdgeS004G027082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-65679098913 : Int) * (992986251910603514032198032229074469036290135283256233791939088973403032777873546584401897602935821233144077865064827568157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-65218442258485663431646118025577343926277455581835137451944620486755245416032137823923045535608119401962555524079766677006272852113341 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanH0) = N3.frac (-65218442258485663431646118025577343926277455581835137451944620486755245416032137823923045535608119401962555524079766677006272852113341) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G027082P03AtanDown) = N3.frac (65679098913) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-65679098913) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (65679098913 : Int) * (6443565239238481175130878035538282889073082853414738212324954520998239548214694920541109105429532544308589615464393423297225374081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (423207558700312713897309414216658011069606415615270870859291483682869910786061380246338180418231213328996412549610530078285143942719425473953 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G027082P03AtanDown) * q11EdgeS004G027082P03AtanP6) = N3.frac (423207558700312713897309414216658011069606415615270870859291483682869910786061380246338180418231213328996412549610530078285143942719425473953) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (423207558700312713897309414216658011069606415615270870859291483682869910786061380246338180418231213328996412549610530078285143942719425473953 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (423207558700312713897309414216658011069606415615270870859291483682869910786061380246338180418231213328996412549610530078285143942719425473953 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G027082P03AtanDown) * q11EdgeS004G027082P03AtanP6) / (13 : Rat)) = N3.frac (423207558700312713897309414216658011069606415615270870859291483682869910786061380246338180418231213328996412549610530078285143942719425473953) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-65218442258485663431646118025577343926277455581835137451944620486755245416032137823923045535608119401962555524079766677006272852113341 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (423207558700312713897309414216658011069606415615270870859291483682869910786061380246338180418231213328996412549610530078285143942719425473953 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1024975363897279083097525512719657046309432061923489573636759486238918767663985524955321134052143375585879831453049356128321869249933073234637217667695028494113 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanH0) - (((-q11EdgeS004G027082P03AtanDown) * q11EdgeS004G027082P03AtanP6) / (13 : Rat))) = N3.frac (-1024975363897279083097525512719657046309432061923489573636759486238918767663985524955321134052143375585879831453049356128321869249933073234637217667695028494113) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-65218442258485663431646118025577343926277455581835137451944620486755245416032137823923045535608119401962555524079766677006272852113341 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (423207558700312713897309414216658011069606415615270870859291483682869910786061380246338180418231213328996412549610530078285143942719425473953 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1024975363897278757227705313478867345381183115096821050039819462480348206009543089145489828784880585905480909415015092801084206049824912955076381773737413550303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanH0) + (((-q11EdgeS004G027082P03AtanDown) * q11EdgeS004G027082P03AtanP6) / (13 : Rat))) = N3.frac (-1024975363897278757227705313478867345381183115096821050039819462480348206009543089145489828784880585905480909415015092801084206049824912955076381773737413550303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2052471841 : Int) * 1099511627776 - (-65679098913 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G027082P03AtanUp - q11EdgeS004G027082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1024975363897278757227705313478867345381183115096821050039819462480348206009543089145489828784880585905480909415015092801084206049824912955076381773737413550303 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1024975363881654405733373772360802451246068317736549316335781281870298125426618103592696901856178453859648132099360159010821565902233195836801543905779431219423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanH0) + (((-q11EdgeS004G027082P03AtanDown) * q11EdgeS004G027082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P03AtanUp - q11EdgeS004G027082P03AtanDown)) = N3.frac (-1024975363881654405733373772360802451246068317736549316335781281870298125426618103592696901856178453859648132099360159010821565902233195836801543905779431219423) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G027082P03AtanSeries.lo = N3.frac (-1024975363897279083097525512719657046309432061923489573636759486238918767663985524955321134052143375585879831453049356128321869249933073234637217667695028494113) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbd9395a1ebab0f8
  have hBridge53 : q11EdgeS004G027082P03AtanSeries.hi = N3.frac (-1024975363881654405733373772360802451246068317736549316335781281870298125426618103592696901856178453859648132099360159010821565902233195836801543905779431219423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e17579ee36084fd
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1024975363897279083097525512719657046309432061923489573636759486238918767663985524955321134052143375585879831453049356128321869249933073234637217667695028494113 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1024975363897279083097525512719657046309432061923489573636759486238918767663985524955321134052143375585879831453049356128321869249933073234637217667695028494113 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanH0) - (((-q11EdgeS004G027082P03AtanDown) * q11EdgeS004G027082P03AtanP6) / (13 : Rat))) = q11EdgeS004G027082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1024975363881654405733373772360802451246068317736549316335781281870298125426618103592696901856178453859648132099360159010821565902233195836801543905779431219423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1024975363881654405733373772360802451246068317736549316335781281870298125426618103592696901856178453859648132099360159010821565902233195836801543905779431219423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G027082P03AtanDown * q11EdgeS004G027082P03AtanH0) + (((-q11EdgeS004G027082P03AtanDown) * q11EdgeS004G027082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P03AtanUp - q11EdgeS004G027082P03AtanDown)) = q11EdgeS004G027082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bdf37c585878a122 : q11EdgeS004G027082P03AtanShifted.lo = N3.frac (956519190140394100423470788608082540031884811360832608864936978977252752952074070215052058377698245194457276701834868937902217528331266351315241803828019382138556481868543151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46b70fa7a4c11f9d : q11EdgeS004G027082P03AtanShifted.hi = N3.frac (956519190141884185775541682515947248538955920268211896949653295792364796716605879656545670096106596710863183842036865468561987289126579065422142165545709676006713535415307089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanShifted_exact : atanS q11EdgeS004G027082P03AtanReduced = q11EdgeS004G027082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082P03AtanReduced q11EdgeS004G027082P03AtanRatio q11EdgeS004G027082P03AtanIndex q11EdgeS004G027082P03AtanSeries q11EdgeS004G027082P03AtanShifted
    q11EdgeS004G027082P03AtanIndex_exact q11EdgeS004G027082P03AtanRatio_exact q11EdgeS004G027082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082P03AtanSeries.lo = N3.frac (-1024975363897279083097525512719657046309432061923489573636759486238918767663985524955321134052143375585879831453049356128321869249933073234637217667695028494113) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbd9395a1ebab0f8
  have hBridge9 : q11EdgeS004G027082P03AtanSeries.hi = N3.frac (-1024975363881654405733373772360802451246068317736549316335781281870298125426618103592696901856178453859648132099360159010821565902233195836801543905779431219423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e17579ee36084fd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1024975363897279083097525512719657046309432061923489573636759486238918767663985524955321134052143375585879831453049356128321869249933073234637217667695028494113 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (956519190140394100423470788608082540031884811360832608864936978977252752952074070215052058377698245194457276701834868937902217528331266351315241803828019382138556481868543151 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G027082P03AtanSeries.lo) = N3.frac (956519190140394100423470788608082540031884811360832608864936978977252752952074070215052058377698245194457276701834868937902217528331266351315241803828019382138556481868543151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1024975363881654405733373772360802451246068317736549316335781281870298125426618103592696901856178453859648132099360159010821565902233195836801543905779431219423 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (956519190141884185775541682515947248538955920268211896949653295792364796716605879656545670096106596710863183842036865468561987289126579065422142165545709676006713535415307089 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G027082P03AtanSeries.hi) = N3.frac (956519190141884185775541682515947248538955920268211896949653295792364796716605879656545670096106596710863183842036865468561987289126579065422142165545709676006713535415307089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082P03AtanShifted.lo = N3.frac (956519190140394100423470788608082540031884811360832608864936978977252752952074070215052058377698245194457276701834868937902217528331266351315241803828019382138556481868543151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdf37c585878a122
  have hBridge21 : q11EdgeS004G027082P03AtanShifted.hi = N3.frac (956519190141884185775541682515947248538955920268211896949653295792364796716605879656545670096106596710863183842036865468561987289126579065422142165545709676006713535415307089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46b70fa7a4c11f9d
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (956519190140394100423470788608082540031884811360832608864936978977252752952074070215052058377698245194457276701834868937902217528331266351315241803828019382138556481868543151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (956519190140394100423470788608082540031884811360832608864936978977252752952074070215052058377698245194457276701834868937902217528331266351315241803828019382138556481868543151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G027082P03AtanSeries.lo) = q11EdgeS004G027082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (956519190141884185775541682515947248538955920268211896949653295792364796716605879656545670096106596710863183842036865468561987289126579065422142165545709676006713535415307089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (956519190141884185775541682515947248538955920268211896949653295792364796716605879656545670096106596710863183842036865468561987289126579065422142165545709676006713535415307089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G027082P03AtanSeries.hi) = q11EdgeS004G027082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0319b0ca3926cfc9 : q11EdgeS004G027082P03AtanPositive.lo = N3.frac (1616966696353726584221454831691319246675425503502002165037878073837925998192805415077743879648325331232100907935502367243685703317510320424256054720967061895491610879267583151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f6f1bf54dd23eed : q11EdgeS004G027082P03AtanPositive.hi = N3.frac (1616966696355216669581717385595444050212204619625692520001016537373260811593019161167898066192236380822102198481749938927615567005334852216063521267190830385475722573106760529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P03AtanPositive_exact : atanP q11EdgeS004G027082P03AtanMagnitude = q11EdgeS004G027082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082P03AtanMagnitude q11EdgeS004G027082P03AtanReduced q11EdgeS004G027082P03AtanShifted q11EdgeS004G027082P03AtanPositive
    q11EdgeS004G027082P03AtanReduced_exact q11EdgeS004G027082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P03AtanMagnitude = N3.frac (2016797078233957471119) (1332430508787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1332430508787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1332430508787499999999 rfl
  have hInt7 : (1 : Int) * 1332430508787500000000 < (2016797078233957471119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 684366569446457471118 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082P03AtanShifted.lo = N3.frac (956519190140394100423470788608082540031884811360832608864936978977252752952074070215052058377698245194457276701834868937902217528331266351315241803828019382138556481868543151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdf37c585878a122
  have hBridge24 : q11EdgeS004G027082P03AtanShifted.hi = N3.frac (956519190141884185775541682515947248538955920268211896949653295792364796716605879656545670096106596710863183842036865468561987289126579065422142165545709676006713535415307089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46b70fa7a4c11f9d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (956519190141884185775541682515947248538955920268211896949653295792364796716605879656545670096106596710863183842036865468561987289126579065422142165545709676006713535415307089 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1616966696353726584221454831691319246675425503502002165037878073837925998192805415077743879648325331232100907935502367243685703317510320424256054720967061895491610879267583151 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P03AtanShifted.hi) = N3.frac (1616966696353726584221454831691319246675425503502002165037878073837925998192805415077743879648325331232100907935502367243685703317510320424256054720967061895491610879267583151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (956519190140394100423470788608082540031884811360832608864936978977252752952074070215052058377698245194457276701834868937902217528331266351315241803828019382138556481868543151 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1616966696355216669581717385595444050212204619625692520001016537373260811593019161167898066192236380822102198481749938927615567005334852216063521267190830385475722573106760529 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P03AtanShifted.lo) = N3.frac (1616966696355216669581717385595444050212204619625692520001016537373260811593019161167898066192236380822102198481749938927615567005334852216063521267190830385475722573106760529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082P03AtanPositive.lo = N3.frac (1616966696353726584221454831691319246675425503502002165037878073837925998192805415077743879648325331232100907935502367243685703317510320424256054720967061895491610879267583151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0319b0ca3926cfc9
  have hBridge46 : q11EdgeS004G027082P03AtanPositive.hi = N3.frac (1616966696355216669581717385595444050212204619625692520001016537373260811593019161167898066192236380822102198481749938927615567005334852216063521267190830385475722573106760529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f6f1bf54dd23eed
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1616966696353726584221454831691319246675425503502002165037878073837925998192805415077743879648325331232100907935502367243685703317510320424256054720967061895491610879267583151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1616966696353726584221454831691319246675425503502002165037878073837925998192805415077743879648325331232100907935502367243685703317510320424256054720967061895491610879267583151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082P03AtanShifted.hi) = q11EdgeS004G027082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1616966696355216669581717385595444050212204619625692520001016537373260811593019161167898066192236380822102198481749938927615567005334852216063521267190830385475722573106760529 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1616966696355216669581717385595444050212204619625692520001016537373260811593019161167898066192236380822102198481749938927615567005334852216063521267190830385475722573106760529 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082P03AtanShifted.lo) = q11EdgeS004G027082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082P03AtanValue_exact : atanI q11EdgeS004G027082P03AtanArgument = q11EdgeS004G027082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082P03AtanArgument q11EdgeS004G027082P03AtanMagnitude q11EdgeS004G027082P03AtanPositive q11EdgeS004G027082P03AtanValue
    q11EdgeS004G027082P03AtanMagnitude_exact q11EdgeS004G027082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P03AtanArgument = N3.frac (2016797078233957471119) (1332430508787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1332430508787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1332430508787499999999 rfl
  have hInt7 : (0 : Int) * 1332430508787500000000 ≤ (2016797078233957471119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2016797078233957471119 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P03AtanPositive.lo = N3.frac (1616966696353726584221454831691319246675425503502002165037878073837925998192805415077743879648325331232100907935502367243685703317510320424256054720967061895491610879267583151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0319b0ca3926cfc9
  have hBridge10 : q11EdgeS004G027082P03AtanPositive.hi = N3.frac (1616966696355216669581717385595444050212204619625692520001016537373260811593019161167898066192236380822102198481749938927615567005334852216063521267190830385475722573106760529) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f6f1bf54dd23eed
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1085173020596 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1616966696353726584221454831691319246675425503502002165037878073837925998192805415077743879648325331232100907935502367243685703317510320424256054720967061895491610879267583151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 69963171727250293373335120829241531543300241865986594135697691113419689899002569909312032574942183065068368535683620400069693168039225226035424058683025615890961025441202176 rfl
  have hInt13 : (1616966696353726584221454831691319246675425503502002165037878073837925998192805415077743879648325331232100907935502367243685703317510320424256054720967061895491610879267583151 : Int) * 1099511627776 < ((1085173020596 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1568368827524768712568266322432971844141129102178567333000689638618695275201537044809764648634172847588950416870160195140043543733176413997155503999799662384109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS004G027082P03AtanPositive.lo) = N3.frac (1085173020596) 1099511627776 := root129_rdn_cert (1085173020596 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1085173020598 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1616966696355216669581717385595444050212204619625692520001016537373260811593019161167898066192236380822102198481749938927615567005334852216063521267190830385475722573106760529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 69997352462699317294940254947236009180180439533045186410910736211538034714648248907029187420803534856437334014809608877701718942113069432004934363608538486401430671016853503 rfl
  have hInt17 : (1616966696355216669581717385595444050212204619625692520001016537373260811593019161167898066192236380822102198481749938927615567005334852216063521267190830385475722573106760529 : Int) * 1099511627776 ≤ (1085173020598 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1568334646789319688646661188314977366504248904511508740725476593520576930385891365812047493788311495797581451391034206662411517959102569791185993694874149513598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS004G027082P03AtanPositive.hi) = N3.frac (1085173020598) 1099511627776 := root129_rup_cert (1085173020598 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082P03AtanValue.lo = N3.frac (271293255149) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G027082P03AtanValue.hi = N3.frac (542586510299) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085173020596 : Int) * 274877906944 = (271293255149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082P03AtanPositive.lo) = q11EdgeS004G027082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1085173020598 : Int) * 549755813888 = (542586510299 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082P03AtanPositive.hi) = q11EdgeS004G027082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082P03 : EV := ⟨⟨((168259683457 : Rat) / 1099511627776), ((168259683463 : Rat) / 1099511627776)⟩, ⟨((509456196141 : Rat) / 1099511627776), ((1018912392287 : Rat) / 2199023255552)⟩, ⟨((271293255149 : Rat) / 274877906944), ((542586510299 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G027082P03AtU_exact : edge q11EdgeS004G027082P03U q11EdgeS004G027082Y = q11EdgeS004G027082P03 := by
  refine q11Edge082_exact q11EdgeS004G027082P03U q11EdgeS004G027082Y q11EdgeS004G027082P03LogArgument q11EdgeS004G027082P03AtanArgument q11EdgeS004G027082P03LogValue q11EdgeS004G027082P03AtanValue q11EdgeS004G027082P03
    q11EdgeS004G027082P03LogArgument_exact q11EdgeS004G027082P03AtanArgument_exact q11EdgeS004G027082P03LogValue_exact q11EdgeS004G027082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P03U = N3.frac (2016797078233957471119) (1520837102381375811250) := rfl
  have hBridge5 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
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
  have hInt17 : 0 < (1520837102381375811250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1520837102381375811249 rfl
  have hInt18 : (0 : Int) * 1520837102381375811250 ≤ (2016797078233957471119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2016797078233957471119 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082P03LogValue.lo = N3.frac (509456196141) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G027082P03LogValue.hi = N3.frac (1018912392287) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (509456196141 : Int) * (1099511627776 : Int) = (509456196141 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.lo) = N3.frac (509456196141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1018912392287 : Int) * (2199023255552 : Int) = (1018912392287 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.hi) = N3.frac (1018912392287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082P03AtanValue.lo = N3.frac (271293255149) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G027082P03AtanValue.hi = N3.frac (542586510299) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((509456196141 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-590055431635 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.lo) - (1 : Rat)) = N3.frac (-590055431635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1520837102381375811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (334435615604296336834776006656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2016797078233957471119 : Int) * (-590055431635 : Int) * (334435615604296336834776006656000 : Int) = (-238004414103508927827070918289913 : Int) * 1520837102381375811250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.lo) - (1 : Rat))) = N3.frac (-238004414103508927827070918289913) (334435615604296336834776006656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2612778246908565131521687552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (271293255149 : Int) * (2612778246908565131521687552 : Int) = (2259246312429994525761484375 : Int) * 1216669681905100649 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082P03AtanValue.lo) = N3.frac (2259246312429994525761484375) (2612778246908565131521687552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (334435615604296336834776006656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2612778246908565131521687552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (334435615604296336834776006656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-238004414103508927827070918289913 : Int) * 2612778246908565131521687552 + (2259246312429994525761484375 : Int) * 334435615604296336834776006656000) * (334435615604296336834776006656000 : Int) = (51179113887530371470399081710087 : Int) * 334435615604296336834776006656000 * 2612778246908565131521687552 := rfl
  have hBridge57 : ((q11EdgeS004G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P03AtanValue.lo)) = N3.frac (51179113887530371470399081710087) (334435615604296336834776006656000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1018912392287 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1180110863265 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1180110863265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1520837102381375811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (668871231208592673669552013312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2016797078233957471119 : Int) * (-1180110863265 : Int) * (668871231208592673669552013312000 : Int) = (-476008828205001058575907879108707 : Int) * 1520837102381375811250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.hi) - (1 : Rat))) = N3.frac (-476008828205001058575907879108707) (668871231208592673669552013312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (307385676106890015473139712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (542586510299 : Int) * (307385676106890015473139712 : Int) = (265793683815783337776640625 : Int) * 1216669681905100649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082P03AtanValue.hi) = N3.frac (265793683815783337776640625) (307385676106890015473139712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (668871231208592673669552013312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (307385676106890015473139712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (668871231208592673669552013312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-476008828205001058575907879108707 : Int) * 307385676106890015473139712 + (265793683815783337776640625 : Int) * 668871231208592673669552013312000) * (668871231208592673669552013312000 : Int) = (102358227778143484426062120891293 : Int) * 668871231208592673669552013312000 * 307385676106890015473139712 := rfl
  have hBridge77 : ((q11EdgeS004G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P03AtanValue.hi)) = N3.frac (102358227778143484426062120891293) (668871231208592673669552013312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (334435615604296336834776006656000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (168259683457 : Int) * 334435615604296336834776006656000 ≤ (51179113887530371470399081710087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285974719012384741956301998784512 rfl
  have hInt80 : (51179113887530371470399081710087 : Int) * 1099511627776 < ((168259683457 : Int)+1) * 334435615604296336834776006656000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48460896591911594878474007871487 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P03AtanValue.lo))) = N3.frac (168259683457) 1099511627776 := root129_rdn_cert (168259683457 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (668871231208592673669552013312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((168259683463 : Int)-1) * 668871231208592673669552013312000 < (102358227778143484426062120891293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617103390456983911658532129210367 rfl
  have hInt84 : (102358227778143484426062120891293 : Int) * 1099511627776 ≤ (168259683463 : Int) * 668871231208592673669552013312000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51767840751608762011019884101632 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P03AtanValue.hi))) = N3.frac (168259683463) 1099511627776 := root129_rup_cert (168259683463 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082P03.g.lo = N3.frac (168259683457) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (168259683457 : Int) * 1099511627776 = (168259683457 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P03AtanValue.lo))) = q11EdgeS004G027082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082P03.g.hi = N3.frac (168259683463) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (168259683463 : Int) * 1099511627776 = (168259683463 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P03AtanValue.hi))) = q11EdgeS004G027082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082P03.l.lo = N3.frac (509456196141) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (509456196141 : Int) * 1099511627776 = (509456196141 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.lo) = q11EdgeS004G027082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082P03.l.hi = N3.frac (1018912392287) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1018912392287 : Int) * 2199023255552 = (1018912392287 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P03LogValue.hi) = q11EdgeS004G027082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082P03.a.lo = N3.frac (271293255149) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (271293255149 : Int) * 274877906944 = (271293255149 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G027082P03AtanValue.lo = q11EdgeS004G027082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082P03.a.hi = N3.frac (542586510299) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (542586510299 : Int) * 549755813888 = (542586510299 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G027082P03AtanValue.hi = q11EdgeS004G027082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082P03_exact : edge (q11EdgeS004G027082X - pinnedEdge 3) q11EdgeS004G027082Y = q11EdgeS004G027082P03 := by
  rw [q11EdgeS004G027082P03U_exact]
  exact q11EdgeS004G027082P03AtU_exact

end Li2Lean.P0.Q11Data
end
