/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G030.Coordinates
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
def q11EdgeS002G030082P04U : Rat := ((515594623345893453331 : Rat) / 314755472843930845000)
def q11EdgeS002G030082P04LogArgument : Rat := ((269534042229711783539028609483244674995561 : Rat) / 99071007685206487618886951142414025000000)
def q11EdgeS002G030082P04AtanArgument : Rat := ((5104897260850430231 : Rat) / 601946537500000000)
theorem q11EdgeS002G030082P04U_exact : q11EdgeS002G030082X - pinnedEdge 4 = q11EdgeS002G030082P04U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 32 - (24 : Int) * 314755472843930845000) * (314755472843930845000 : Int) = (515594623345893453331 : Int) * 314755472843930845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G030082X - pinnedEdge 4) = N3.frac (515594623345893453331) (314755472843930845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082P04U = N3.frac (515594623345893453331) (314755472843930845000) := rfl
  have hInt9 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (515594623345893453331 : Int) * 314755472843930845000 = (515594623345893453331 : Int) * 314755472843930845000 := rfl
  have hBridge12 : (q11EdgeS002G030082X - pinnedEdge 4) = q11EdgeS002G030082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082P04LogArgument_exact : q11EdgeS002G030082P04U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082P04LogArgument := by
  have hBridge1 : q11EdgeS002G030082P04U = N3.frac (515594623345893453331) (314755472843930845000) := rfl
  have hInt2 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515594623345893453331 : Int) * (515594623345893453331 : Int) * (99071007685206487618886951142414025000000 : Int) = (265837815623193738456372359483244674995561 : Int) * 314755472843930845000 * 314755472843930845000 := rfl
  have hBridge6 : (q11EdgeS002G030082P04U * q11EdgeS002G030082P04U) = N3.frac (265837815623193738456372359483244674995561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04U ^ 2) = (q11EdgeS002G030082P04U * q11EdgeS002G030082P04U) := pow_two q11EdgeS002G030082P04U
  have hBridge8 : (q11EdgeS002G030082P04U ^ 2) = N3.frac (265837815623193738456372359483244674995561) (99071007685206487618886951142414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt10 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12159320057500000 : Int) * (12159320057500000 : Int) * (3962840307408259504755478045696561 : Int) = (147849064260721803306250000000000 : Int) * 62951094568786169 * 62951094568786169 := rfl
  have hBridge14 : (q11EdgeS002G030082Y * q11EdgeS002G030082Y) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G030082Y ^ 2) = (q11EdgeS002G030082Y * q11EdgeS002G030082Y) := pow_two q11EdgeS002G030082Y
  have hBridge16 : (q11EdgeS002G030082Y ^ 2) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := hBridge15.trans hBridge14
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((265837815623193738456372359483244674995561 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 99071007685206487618886951142414025000000) * (99071007685206487618886951142414025000000 : Int) = (269534042229711783539028609483244674995561 : Int) * 99071007685206487618886951142414025000000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082P04U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (269534042229711783539028609483244674995561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082P04LogArgument = N3.frac (269534042229711783539028609483244674995561) (99071007685206487618886951142414025000000) := rfl
  have hInt23 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (269534042229711783539028609483244674995561 : Int) * 99071007685206487618886951142414025000000 = (269534042229711783539028609483244674995561 : Int) * 99071007685206487618886951142414025000000 := rfl
  have hBridge26 : ((q11EdgeS002G030082P04U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082P04AtanArgument_exact : q11EdgeS002G030082P04U / q11EdgeS002G030082Y = q11EdgeS002G030082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G030082P04U = N3.frac (515594623345893453331) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (601946537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (515594623345893453331 : Int) * 62951094568786169 * (601946537500000000 : Int) = (5104897260850430231 : Int) * 314755472843930845000 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082P04U / q11EdgeS002G030082Y) = N3.frac (5104897260850430231) (601946537500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082P04AtanArgument = N3.frac (5104897260850430231) (601946537500000000) := rfl
  have hInt10 : (601946537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (601946537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104897260850430231 : Int) * 601946537500000000 = (5104897260850430231 : Int) * 601946537500000000 := rfl
  have hBridge13 : (q11EdgeS002G030082P04U / q11EdgeS002G030082Y) = q11EdgeS002G030082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082P04LogK : Int := 2
def q11EdgeS002G030082P04LogDown : Rat := ((747836880933 : Rat) / 1099511627776)
def q11EdgeS002G030082P04LogUp : Rat := ((373918440467 : Rat) / 549755813888)
def q11EdgeS002G030082P04LogY : Rat := ((-351674746843 : Rat) / 1847348508709)
theorem q11EdgeS002G030082P04LogK_exact : logRed q11EdgeS002G030082P04LogArgument = q11EdgeS002G030082P04LogK := by
  have hBridge1 : q11EdgeS002G030082P04LogArgument = N3.frac (269534042229711783539028609483244674995561) (99071007685206487618886951142414025000000) := rfl
  have hInt2 : (99071007685206487618886951142414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5077089969815571955468494413849291462041 : Int) * 269534042229711783539028609483244674995561 + (-13812805726943831302052740302263845513075 : Int) * 99071007685206487618886951142414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082P04LogArgument.num = (269534042229711783539028609483244674995561 : Int) ∧ q11EdgeS002G030082P04LogArgument.den = (99071007685206487618886951142414025000000 : Nat) := N3.canonical hInt2 (5077089969815571955468494413849291462041) (-13812805726943831302052740302263845513075) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 269534042229711783539028609483244674995561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (269534042229711783539028609483244674995561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 269534042229711783539028609483244674995561 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99071007685206487618886951142414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99071007685206487618886951142414025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99071007685206487618886951142414025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (198142015370412975237773902284828050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (269534042229711783539028609483244674995561 : Int) * 1 * (198142015370412975237773902284828050000000 : Int) = (269534042229711783539028609483244674995561 : Int) * 99071007685206487618886951142414025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082P04LogArgument / pow2z (1 : Int)) = N3.frac (269534042229711783539028609483244674995561) (198142015370412975237773902284828050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (198142015370412975237773902284828050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198142015370412975237773902284828049999999 rfl
  have hInt41 : (4 : Int) * 198142015370412975237773902284828050000000 < (269534042229711783539028609483244674995561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16034065207483449665990219310421824986682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G030082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G030082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 269534042229711783539028609483244674995561 : Int) - (Nat.log2 99071007685206487618886951142414025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G030082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G030082P04LogDown_exact : rdn (q11EdgeS002G030082P04LogArgument / pow2z q11EdgeS002G030082P04LogK) = q11EdgeS002G030082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G030082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P04LogArgument = N3.frac (269534042229711783539028609483244674995561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396284030740825950475547804569656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (269534042229711783539028609483244674995561 : Int) * 1 * (396284030740825950475547804569656100000000 : Int) = (269534042229711783539028609483244674995561 : Int) * 99071007685206487618886951142414025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P04LogArgument / pow2z q11EdgeS002G030082P04LogK) = N3.frac (269534042229711783539028609483244674995561) (396284030740825950475547804569656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396284030740825950475547804569656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (747836880933 : Int) * 396284030740825950475547804569656100000000 ≤ (269534042229711783539028609483244674995561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259159522466710184848720641996219384302336 rfl
  have hInt18 : (269534042229711783539028609483244674995561 : Int) * 1099511627776 < ((747836880933 : Int)+1) * 396284030740825950475547804569656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137124508274115765626827162573436715697663 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082P04LogArgument / pow2z q11EdgeS002G030082P04LogK)) = N3.frac (747836880933) 1099511627776 := root129_rdn_cert (747836880933 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P04LogDown = N3.frac (747836880933) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747836880933 : Int) * 1099511627776 = (747836880933 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082P04LogArgument / pow2z q11EdgeS002G030082P04LogK)) = q11EdgeS002G030082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P04LogUp_exact : rup (q11EdgeS002G030082P04LogArgument / pow2z q11EdgeS002G030082P04LogK) = q11EdgeS002G030082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G030082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P04LogArgument = N3.frac (269534042229711783539028609483244674995561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396284030740825950475547804569656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (269534042229711783539028609483244674995561 : Int) * 1 * (396284030740825950475547804569656100000000 : Int) = (269534042229711783539028609483244674995561 : Int) * 99071007685206487618886951142414025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P04LogArgument / pow2z q11EdgeS002G030082P04LogK) = N3.frac (269534042229711783539028609483244674995561) (396284030740825950475547804569656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396284030740825950475547804569656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((747836880934 : Int)-1) * 396284030740825950475547804569656100000000 < (269534042229711783539028609483244674995561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259159522466710184848720641996219384302335 rfl
  have hInt18 : (269534042229711783539028609483244674995561 : Int) * 1099511627776 ≤ (747836880934 : Int) * 396284030740825950475547804569656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137124508274115765626827162573436715697664 rfl
  have hBridge19 : (rup (q11EdgeS002G030082P04LogArgument / pow2z q11EdgeS002G030082P04LogK)) = N3.frac (747836880934) 1099511627776 := root129_rup_cert (747836880934 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P04LogUp = N3.frac (373918440467) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747836880934 : Int) * 549755813888 = (373918440467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082P04LogArgument / pow2z q11EdgeS002G030082P04LogK)) = q11EdgeS002G030082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P04LogY_exact : logCoordinate q11EdgeS002G030082P04LogDown = q11EdgeS002G030082P04LogY := by
  have hBridge1 : q11EdgeS002G030082P04LogDown = N3.frac (747836880933) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((747836880933 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-351674746843 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082P04LogDown - (1 : Rat)) = N3.frac (-351674746843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((747836880933 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1847348508709 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082P04LogDown + (1 : Rat)) = N3.frac (1847348508709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-351674746843 : Int) * 1099511627776 * (1847348508709 : Int) = (-351674746843 : Int) * 1099511627776 * (1847348508709 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082P04LogDown - (1 : Rat)) / (q11EdgeS002G030082P04LogDown + (1 : Rat))) = N3.frac (-351674746843) (1847348508709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082P04LogDown = ((q11EdgeS002G030082P04LogDown - (1 : Rat)) / (q11EdgeS002G030082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082P04LogDown = N3.frac (-351674746843) (1847348508709) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt23 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-351674746843 : Int) * 1847348508709 = (-351674746843 : Int) * 1847348508709 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082P04LogDown = q11EdgeS002G030082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082P04LogH0 : Rat := ((231965844154964825932355734185240331638210643592443582020864363648943372997691255517094504564722766207739977504373191162754964 : Rat) / 229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495)
def q11EdgeS002G030082P04LogH1 : Rat := ((22880354806924375125095267053963042686567352378719419605739547960476273350129182019798589648292822181 : Rat) / 67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895)
def q11EdgeS002G030082P04LogH2 : Rat := ((4039661835212005120788758117329234817971190545467056880616573690516972276384 : Rat) / 19674250872852765865387296274087161167781130077083098604197449771530053424295)
def q11EdgeS002G030082P04LogH3 : Rat := ((1186465927180345428689226975376844352079984128911615 : Rat) / 8071022758707658237128993487771495670461712788022373)
def q11EdgeS002G030082P04LogH4 : Rat := ((38652737787026821983513332 : Rat) / 337856954750307258635821419)
def q11EdgeS002G030082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P04LogP1 : Rat := ((123675127567088138466649 : Rat) / 3412696512629366248846681)
def q11EdgeS002G030082P04LogP2 : Rat := ((15295537178735524411701757468415269236885289201 : Rat) / 11646497487312638148815286418140686393162644715761)
def q11EdgeS002G030082P04LogP3 : Rat := ((1891677511787255386565364003034705696898403489557880073709881058357449 : Rat) / 39745961359298516899772315705226588217739656721379997180196868225313239241)
def q11EdgeS002G030082P04LogP4 : Rat := ((233953457586080685653562615372379039130051707352564380784862645273386296573060377841407218401 : Rat) / 135640903721979593998132873204216119757226478867187639933754628165915941914024303983710976481809121)
def q11EdgeS002G030082P04LogP5 : Rat := ((28934223711719872980778052232760232454029061254790702366530390740519551771447411440717056135642542969097264397608249 : Rat) / 462901239101895384938280299107964225629591467514236178434497778216509709303354286264399444650331660792490792014542636377401)
def q11EdgeS002G030082P04LogP6 : Rat := ((3578443808601621741978392275815557747851405931544860132907257014428118885409547659089357322072016578508239904298594933442245912729853787601 : Rat) / 1579741444374850809207806984175219294063713098702546794690157031704831647987250983392720932676540243331191377204713205676628665091850153272102256081)
theorem q11EdgeS002G030082P04LogH6_exact : hsum (q11EdgeS002G030082P04LogY ^ 2) 6 0 = q11EdgeS002G030082P04LogH6 := by
  have hBridge1 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt2 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge6 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge8 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082P04LogH5_exact : hsum (q11EdgeS002G030082P04LogY ^ 2) 5 1 = q11EdgeS002G030082P04LogH5 := by
  have hBridge1 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt2 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge6 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge8 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123675127567088138466649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3412696512629366248846681 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH6)) = q11EdgeS002G030082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P04LogY ^ 2) 5 0 q11EdgeS002G030082P04LogH6 q11EdgeS002G030082P04LogH5 q11EdgeS002G030082P04LogH6_exact hBridge32
theorem q11EdgeS002G030082P04LogH4_exact : hsum (q11EdgeS002G030082P04LogY ^ 2) 4 2 = q11EdgeS002G030082P04LogH4 := by
  have hBridge1 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt2 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge6 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge8 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P04LogH4 = N3.frac (38652737787026821983513332) (337856954750307258635821419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37539661638923028737313491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123675127567088138466649 : Int) * (1 : Int) * (37539661638923028737313491 : Int) = (123675127567088138466649 : Int) * 3412696512629366248846681 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH5) = N3.frac (123675127567088138466649) (37539661638923028737313491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37539661638923028737313491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (337856954750307258635821419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37539661638923028737313491 + (123675127567088138466649 : Int) * 9) * (337856954750307258635821419 : Int) = (38652737787026821983513332 : Int) * 9 * 37539661638923028737313491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH5)) = N3.frac (38652737787026821983513332) (337856954750307258635821419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (337856954750307258635821419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (337856954750307258635821419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38652737787026821983513332 : Int) * 337856954750307258635821419 = (38652737787026821983513332 : Int) * 337856954750307258635821419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH5)) = q11EdgeS002G030082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P04LogY ^ 2) 4 1 q11EdgeS002G030082P04LogH5 q11EdgeS002G030082P04LogH4 q11EdgeS002G030082P04LogH5_exact hBridge32
theorem q11EdgeS002G030082P04LogH3_exact : hsum (q11EdgeS002G030082P04LogY ^ 2) 3 3 = q11EdgeS002G030082P04LogH3 := by
  have hBridge1 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt2 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge6 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge8 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P04LogH3 = N3.frac (1186465927180345428689226975376844352079984128911615) (8071022758707658237128993487771495670461712788022373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P04LogH4 = N3.frac (38652737787026821983513332) (337856954750307258635821419) := rfl
  have hInt19 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (337856954750307258635821419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1153003251243951176732713355395927952923101826860339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123675127567088138466649 : Int) * (38652737787026821983513332 : Int) * (1153003251243951176732713355395927952923101826860339 : Int) = (4780382276627750279501945711559485593840328864468 : Int) * 3412696512629366248846681 * 337856954750307258635821419 := rfl
  have hBridge23 : ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH4) = N3.frac (4780382276627750279501945711559485593840328864468) (1153003251243951176732713355395927952923101826860339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1153003251243951176732713355395927952923101826860339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8071022758707658237128993487771495670461712788022373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1153003251243951176732713355395927952923101826860339 + (4780382276627750279501945711559485593840328864468 : Int) * 7) * (8071022758707658237128993487771495670461712788022373 : Int) = (1186465927180345428689226975376844352079984128911615 : Int) * 7 * 1153003251243951176732713355395927952923101826860339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH4)) = N3.frac (1186465927180345428689226975376844352079984128911615) (8071022758707658237128993487771495670461712788022373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8071022758707658237128993487771495670461712788022373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8071022758707658237128993487771495670461712788022373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1186465927180345428689226975376844352079984128911615 : Int) * 8071022758707658237128993487771495670461712788022373 = (1186465927180345428689226975376844352079984128911615 : Int) * 8071022758707658237128993487771495670461712788022373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH4)) = q11EdgeS002G030082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P04LogY ^ 2) 3 2 q11EdgeS002G030082P04LogH4 q11EdgeS002G030082P04LogH3 q11EdgeS002G030082P04LogH4_exact hBridge32
theorem q11EdgeS002G030082P04LogH2_exact : hsum (q11EdgeS002G030082P04LogY ^ 2) 2 4 = q11EdgeS002G030082P04LogH2 := by
  have hBridge1 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt2 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge6 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge8 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P04LogH2 = N3.frac (4039661835212005120788758117329234817971190545467056880616573690516972276384) (19674250872852765865387296274087161167781130077083098604197449771530053424295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P04LogH3 = N3.frac (1186465927180345428689226975376844352079984128911615) (8071022758707658237128993487771495670461712788022373) := rfl
  have hInt19 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8071022758707658237128993487771495670461712788022373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3934850174570553173077459254817432233556226015416619720839489954306010684859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123675127567088138466649 : Int) * (1186465927180345428689226975376844352079984128911615 : Int) * (3934850174570553173077459254817432233556226015416619720839489954306010684859 : Int) = (20962332128290389542259772502360516882992906010087431955416747242192318305 : Int) * 3412696512629366248846681 * 8071022758707658237128993487771495670461712788022373 := rfl
  have hBridge23 : ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH3) = N3.frac (20962332128290389542259772502360516882992906010087431955416747242192318305) (3934850174570553173077459254817432233556226015416619720839489954306010684859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3934850174570553173077459254817432233556226015416619720839489954306010684859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19674250872852765865387296274087161167781130077083098604197449771530053424295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3934850174570553173077459254817432233556226015416619720839489954306010684859 + (20962332128290389542259772502360516882992906010087431955416747242192318305 : Int) * 5) * (19674250872852765865387296274087161167781130077083098604197449771530053424295 : Int) = (4039661835212005120788758117329234817971190545467056880616573690516972276384 : Int) * 5 * 3934850174570553173077459254817432233556226015416619720839489954306010684859 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH3)) = N3.frac (4039661835212005120788758117329234817971190545467056880616573690516972276384) (19674250872852765865387296274087161167781130077083098604197449771530053424295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19674250872852765865387296274087161167781130077083098604197449771530053424295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19674250872852765865387296274087161167781130077083098604197449771530053424295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4039661835212005120788758117329234817971190545467056880616573690516972276384 : Int) * 19674250872852765865387296274087161167781130077083098604197449771530053424295 = (4039661835212005120788758117329234817971190545467056880616573690516972276384 : Int) * 19674250872852765865387296274087161167781130077083098604197449771530053424295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH3)) = q11EdgeS002G030082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P04LogY ^ 2) 2 3 q11EdgeS002G030082P04LogH3 q11EdgeS002G030082P04LogH2 q11EdgeS002G030082P04LogH3_exact hBridge32
theorem q11EdgeS002G030082P04LogH1_exact : hsum (q11EdgeS002G030082P04LogY ^ 2) 1 5 = q11EdgeS002G030082P04LogH1 := by
  have hBridge1 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt2 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge6 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge8 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P04LogH1 = N3.frac (22880354806924375125095267053963042686567352378719419605739547960476273350129182019798589648292822181) (67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P04LogH2 = N3.frac (4039661835212005120788758117329234817971190545467056880616573690516972276384) (19674250872852765865387296274087161167781130077083098604197449771530053424295) := rfl
  have hInt19 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19674250872852765865387296274087161167781130077083098604197449771530053424295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123675127567088138466649 : Int) * (4039661835212005120788758117329234817971190545467056880616573690516972276384 : Int) * (67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 : Int) = (499605692797742115403342975267382926624983365633459016670034313100142934315171862486278528794317216 : Int) * 3412696512629366248846681 * 19674250872852765865387296274087161167781130077083098604197449771530053424295 := rfl
  have hBridge23 : ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH2) = N3.frac (499605692797742115403342975267382926624983365633459016670034313100142934315171862486278528794317216) (67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 + (499605692797742115403342975267382926624983365633459016670034313100142934315171862486278528794317216 : Int) * 3) * (67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 : Int) = (22880354806924375125095267053963042686567352378719419605739547960476273350129182019798589648292822181 : Int) * 3 * 67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH2)) = N3.frac (22880354806924375125095267053963042686567352378719419605739547960476273350129182019798589648292822181) (67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22880354806924375125095267053963042686567352378719419605739547960476273350129182019798589648292822181 : Int) * 67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 = (22880354806924375125095267053963042686567352378719419605739547960476273350129182019798589648292822181 : Int) * 67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH2)) = q11EdgeS002G030082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P04LogY ^ 2) 1 4 q11EdgeS002G030082P04LogH2 q11EdgeS002G030082P04LogH1 q11EdgeS002G030082P04LogH2_exact hBridge32
theorem q11EdgeS002G030082P04LogH0_exact : hsum (q11EdgeS002G030082P04LogY ^ 2) 0 6 = q11EdgeS002G030082P04LogH0 := by
  have hBridge1 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt2 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge6 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge8 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P04LogH0 = N3.frac (231965844154964825932355734185240331638210643592443582020864363648943372997691255517094504564722766207739977504373191162754964) (229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P04LogH1 = N3.frac (22880354806924375125095267053963042686567352378719419605739547960476273350129182019798589648292822181) (67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895) := rfl
  have hInt19 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123675127567088138466649 : Int) * (22880354806924375125095267053963042686567352378719419605739547960476273350129182019798589648292822181 : Int) * (229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 : Int) = (2829730799526610387906986126798039951562867172896673695787963431771066892530883816216779462808594115457035457174586155941469 : Int) * 3412696512629366248846681 * 67142247342379899029075772236086979279827107039257881767208540942128391247442030471936933358495514895 := rfl
  have hBridge23 : ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH1) = N3.frac (2829730799526610387906986126798039951562867172896673695787963431771066892530883816216779462808594115457035457174586155941469) (229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 + (2829730799526610387906986126798039951562867172896673695787963431771066892530883816216779462808594115457035457174586155941469 : Int) * 1) * (229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 : Int) = (231965844154964825932355734185240331638210643592443582020864363648943372997691255517094504564722766207739977504373191162754964 : Int) * 1 * 229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH1)) = N3.frac (231965844154964825932355734185240331638210643592443582020864363648943372997691255517094504564722766207739977504373191162754964) (229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231965844154964825932355734185240331638210643592443582020864363648943372997691255517094504564722766207739977504373191162754964 : Int) * 229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 = (231965844154964825932355734185240331638210643592443582020864363648943372997691255517094504564722766207739977504373191162754964 : Int) * 229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P04LogY ^ 2) * q11EdgeS002G030082P04LogH1)) = q11EdgeS002G030082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P04LogY ^ 2) 0 5 q11EdgeS002G030082P04LogH1 q11EdgeS002G030082P04LogH0 q11EdgeS002G030082P04LogH1_exact hBridge32
theorem q11EdgeS002G030082P04LogP0_exact : (q11EdgeS002G030082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P04LogP0 := by
  have hBridge1 : q11EdgeS002G030082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082P04LogP1_exact : (q11EdgeS002G030082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P04LogP1 := by
  have hBridge1 : q11EdgeS002G030082P04LogP1 = N3.frac (123675127567088138466649) (3412696512629366248846681) := rfl
  have hBridge2 : q11EdgeS002G030082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt4 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge8 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge10 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (123675127567088138466649 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1 * 3412696512629366248846681 := rfl
  have hBridge15 : (q11EdgeS002G030082P04LogP0 * (q11EdgeS002G030082P04LogY ^ 2)) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123675127567088138466649 : Int) * 3412696512629366248846681 = (123675127567088138466649 : Int) * 3412696512629366248846681 := rfl
  have hBridge19 : (q11EdgeS002G030082P04LogP0 * (q11EdgeS002G030082P04LogY ^ 2)) = q11EdgeS002G030082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P04LogY ^ 2) 0 q11EdgeS002G030082P04LogP0 q11EdgeS002G030082P04LogP1 q11EdgeS002G030082P04LogP0_exact hBridge19
theorem q11EdgeS002G030082P04LogP2_exact : (q11EdgeS002G030082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P04LogP2 := by
  have hBridge1 : q11EdgeS002G030082P04LogP2 = N3.frac (15295537178735524411701757468415269236885289201) (11646497487312638148815286418140686393162644715761) := rfl
  have hBridge2 : q11EdgeS002G030082P04LogP1 = N3.frac (123675127567088138466649) (3412696512629366248846681) := rfl
  have hBridge3 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt4 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge8 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge10 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge9.trans hBridge8
  have hInt11 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11646497487312638148815286418140686393162644715761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123675127567088138466649 : Int) * (123675127567088138466649 : Int) * (11646497487312638148815286418140686393162644715761 : Int) = (15295537178735524411701757468415269236885289201 : Int) * 3412696512629366248846681 * 3412696512629366248846681 := rfl
  have hBridge15 : (q11EdgeS002G030082P04LogP1 * (q11EdgeS002G030082P04LogY ^ 2)) = N3.frac (15295537178735524411701757468415269236885289201) (11646497487312638148815286418140686393162644715761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11646497487312638148815286418140686393162644715761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11646497487312638148815286418140686393162644715761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15295537178735524411701757468415269236885289201 : Int) * 11646497487312638148815286418140686393162644715761 = (15295537178735524411701757468415269236885289201 : Int) * 11646497487312638148815286418140686393162644715761 := rfl
  have hBridge19 : (q11EdgeS002G030082P04LogP1 * (q11EdgeS002G030082P04LogY ^ 2)) = q11EdgeS002G030082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P04LogY ^ 2) 1 q11EdgeS002G030082P04LogP1 q11EdgeS002G030082P04LogP2 q11EdgeS002G030082P04LogP1_exact hBridge19
theorem q11EdgeS002G030082P04LogP3_exact : (q11EdgeS002G030082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P04LogP3 := by
  have hBridge1 : q11EdgeS002G030082P04LogP3 = N3.frac (1891677511787255386565364003034705696898403489557880073709881058357449) (39745961359298516899772315705226588217739656721379997180196868225313239241) := rfl
  have hBridge2 : q11EdgeS002G030082P04LogP2 = N3.frac (15295537178735524411701757468415269236885289201) (11646497487312638148815286418140686393162644715761) := rfl
  have hBridge3 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt4 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge8 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge10 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge9.trans hBridge8
  have hInt11 : (11646497487312638148815286418140686393162644715761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39745961359298516899772315705226588217739656721379997180196868225313239241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15295537178735524411701757468415269236885289201 : Int) * (123675127567088138466649 : Int) * (39745961359298516899772315705226588217739656721379997180196868225313239241 : Int) = (1891677511787255386565364003034705696898403489557880073709881058357449 : Int) * 11646497487312638148815286418140686393162644715761 * 3412696512629366248846681 := rfl
  have hBridge15 : (q11EdgeS002G030082P04LogP2 * (q11EdgeS002G030082P04LogY ^ 2)) = N3.frac (1891677511787255386565364003034705696898403489557880073709881058357449) (39745961359298516899772315705226588217739656721379997180196868225313239241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39745961359298516899772315705226588217739656721379997180196868225313239241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39745961359298516899772315705226588217739656721379997180196868225313239241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1891677511787255386565364003034705696898403489557880073709881058357449 : Int) * 39745961359298516899772315705226588217739656721379997180196868225313239241 = (1891677511787255386565364003034705696898403489557880073709881058357449 : Int) * 39745961359298516899772315705226588217739656721379997180196868225313239241 := rfl
  have hBridge19 : (q11EdgeS002G030082P04LogP2 * (q11EdgeS002G030082P04LogY ^ 2)) = q11EdgeS002G030082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P04LogY ^ 2) 2 q11EdgeS002G030082P04LogP2 q11EdgeS002G030082P04LogP3 q11EdgeS002G030082P04LogP2_exact hBridge19
theorem q11EdgeS002G030082P04LogP4_exact : (q11EdgeS002G030082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P04LogP4 := by
  have hBridge1 : q11EdgeS002G030082P04LogP4 = N3.frac (233953457586080685653562615372379039130051707352564380784862645273386296573060377841407218401) (135640903721979593998132873204216119757226478867187639933754628165915941914024303983710976481809121) := rfl
  have hBridge2 : q11EdgeS002G030082P04LogP3 = N3.frac (1891677511787255386565364003034705696898403489557880073709881058357449) (39745961359298516899772315705226588217739656721379997180196868225313239241) := rfl
  have hBridge3 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt4 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge8 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge10 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge9.trans hBridge8
  have hInt11 : (39745961359298516899772315705226588217739656721379997180196868225313239241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (135640903721979593998132873204216119757226478867187639933754628165915941914024303983710976481809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1891677511787255386565364003034705696898403489557880073709881058357449 : Int) * (123675127567088138466649 : Int) * (135640903721979593998132873204216119757226478867187639933754628165915941914024303983710976481809121 : Int) = (233953457586080685653562615372379039130051707352564380784862645273386296573060377841407218401 : Int) * 39745961359298516899772315705226588217739656721379997180196868225313239241 * 3412696512629366248846681 := rfl
  have hBridge15 : (q11EdgeS002G030082P04LogP3 * (q11EdgeS002G030082P04LogY ^ 2)) = N3.frac (233953457586080685653562615372379039130051707352564380784862645273386296573060377841407218401) (135640903721979593998132873204216119757226478867187639933754628165915941914024303983710976481809121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135640903721979593998132873204216119757226478867187639933754628165915941914024303983710976481809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (135640903721979593998132873204216119757226478867187639933754628165915941914024303983710976481809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233953457586080685653562615372379039130051707352564380784862645273386296573060377841407218401 : Int) * 135640903721979593998132873204216119757226478867187639933754628165915941914024303983710976481809121 = (233953457586080685653562615372379039130051707352564380784862645273386296573060377841407218401 : Int) * 135640903721979593998132873204216119757226478867187639933754628165915941914024303983710976481809121 := rfl
  have hBridge19 : (q11EdgeS002G030082P04LogP3 * (q11EdgeS002G030082P04LogY ^ 2)) = q11EdgeS002G030082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P04LogY ^ 2) 3 q11EdgeS002G030082P04LogP3 q11EdgeS002G030082P04LogP4 q11EdgeS002G030082P04LogP3_exact hBridge19
theorem q11EdgeS002G030082P04LogP5_exact : (q11EdgeS002G030082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P04LogP5 := by
  have hBridge1 : q11EdgeS002G030082P04LogP5 = N3.frac (28934223711719872980778052232760232454029061254790702366530390740519551771447411440717056135642542969097264397608249) (462901239101895384938280299107964225629591467514236178434497778216509709303354286264399444650331660792490792014542636377401) := rfl
  have hBridge2 : q11EdgeS002G030082P04LogP4 = N3.frac (233953457586080685653562615372379039130051707352564380784862645273386296573060377841407218401) (135640903721979593998132873204216119757226478867187639933754628165915941914024303983710976481809121) := rfl
  have hBridge3 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt4 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge8 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge10 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge9.trans hBridge8
  have hInt11 : (135640903721979593998132873204216119757226478867187639933754628165915941914024303983710976481809121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (462901239101895384938280299107964225629591467514236178434497778216509709303354286264399444650331660792490792014542636377401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233953457586080685653562615372379039130051707352564380784862645273386296573060377841407218401 : Int) * (123675127567088138466649 : Int) * (462901239101895384938280299107964225629591467514236178434497778216509709303354286264399444650331660792490792014542636377401 : Int) = (28934223711719872980778052232760232454029061254790702366530390740519551771447411440717056135642542969097264397608249 : Int) * 135640903721979593998132873204216119757226478867187639933754628165915941914024303983710976481809121 * 3412696512629366248846681 := rfl
  have hBridge15 : (q11EdgeS002G030082P04LogP4 * (q11EdgeS002G030082P04LogY ^ 2)) = N3.frac (28934223711719872980778052232760232454029061254790702366530390740519551771447411440717056135642542969097264397608249) (462901239101895384938280299107964225629591467514236178434497778216509709303354286264399444650331660792490792014542636377401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (462901239101895384938280299107964225629591467514236178434497778216509709303354286264399444650331660792490792014542636377401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (462901239101895384938280299107964225629591467514236178434497778216509709303354286264399444650331660792490792014542636377401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28934223711719872980778052232760232454029061254790702366530390740519551771447411440717056135642542969097264397608249 : Int) * 462901239101895384938280299107964225629591467514236178434497778216509709303354286264399444650331660792490792014542636377401 = (28934223711719872980778052232760232454029061254790702366530390740519551771447411440717056135642542969097264397608249 : Int) * 462901239101895384938280299107964225629591467514236178434497778216509709303354286264399444650331660792490792014542636377401 := rfl
  have hBridge19 : (q11EdgeS002G030082P04LogP4 * (q11EdgeS002G030082P04LogY ^ 2)) = q11EdgeS002G030082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P04LogY ^ 2) 4 q11EdgeS002G030082P04LogP4 q11EdgeS002G030082P04LogP5 q11EdgeS002G030082P04LogP4_exact hBridge19
theorem q11EdgeS002G030082P04LogP6_exact : (q11EdgeS002G030082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P04LogP6 := by
  have hBridge1 : q11EdgeS002G030082P04LogP6 = N3.frac (3578443808601621741978392275815557747851405931544860132907257014428118885409547659089357322072016578508239904298594933442245912729853787601) (1579741444374850809207806984175219294063713098702546794690157031704831647987250983392720932676540243331191377204713205676628665091850153272102256081) := rfl
  have hBridge2 : q11EdgeS002G030082P04LogP5 = N3.frac (28934223711719872980778052232760232454029061254790702366530390740519551771447411440717056135642542969097264397608249) (462901239101895384938280299107964225629591467514236178434497778216509709303354286264399444650331660792490792014542636377401) := rfl
  have hBridge3 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hInt4 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge8 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge10 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge9.trans hBridge8
  have hInt11 : (462901239101895384938280299107964225629591467514236178434497778216509709303354286264399444650331660792490792014542636377401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1579741444374850809207806984175219294063713098702546794690157031704831647987250983392720932676540243331191377204713205676628665091850153272102256081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28934223711719872980778052232760232454029061254790702366530390740519551771447411440717056135642542969097264397608249 : Int) * (123675127567088138466649 : Int) * (1579741444374850809207806984175219294063713098702546794690157031704831647987250983392720932676540243331191377204713205676628665091850153272102256081 : Int) = (3578443808601621741978392275815557747851405931544860132907257014428118885409547659089357322072016578508239904298594933442245912729853787601 : Int) * 462901239101895384938280299107964225629591467514236178434497778216509709303354286264399444650331660792490792014542636377401 * 3412696512629366248846681 := rfl
  have hBridge15 : (q11EdgeS002G030082P04LogP5 * (q11EdgeS002G030082P04LogY ^ 2)) = N3.frac (3578443808601621741978392275815557747851405931544860132907257014428118885409547659089357322072016578508239904298594933442245912729853787601) (1579741444374850809207806984175219294063713098702546794690157031704831647987250983392720932676540243331191377204713205676628665091850153272102256081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1579741444374850809207806984175219294063713098702546794690157031704831647987250983392720932676540243331191377204713205676628665091850153272102256081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1579741444374850809207806984175219294063713098702546794690157031704831647987250983392720932676540243331191377204713205676628665091850153272102256081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3578443808601621741978392275815557747851405931544860132907257014428118885409547659089357322072016578508239904298594933442245912729853787601 : Int) * 1579741444374850809207806984175219294063713098702546794690157031704831647987250983392720932676540243331191377204713205676628665091850153272102256081 = (3578443808601621741978392275815557747851405931544860132907257014428118885409547659089357322072016578508239904298594933442245912729853787601 : Int) * 1579741444374850809207806984175219294063713098702546794690157031704831647987250983392720932676540243331191377204713205676628665091850153272102256081 := rfl
  have hBridge19 : (q11EdgeS002G030082P04LogP5 * (q11EdgeS002G030082P04LogY ^ 2)) = q11EdgeS002G030082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P04LogY ^ 2) 5 q11EdgeS002G030082P04LogP5 q11EdgeS002G030082P04LogP6 q11EdgeS002G030082P04LogP5_exact hBridge19
def q11EdgeS002G030082P04LogPositive : QI := ⟨((275113712445 : Rat) / 274877906944), ((1100454851751 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082P04LogPositive_exact : logPos q11EdgeS002G030082P04LogArgument q11EdgeS002G030082P04LogK = q11EdgeS002G030082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082P04LogArgument q11EdgeS002G030082P04LogK q11EdgeS002G030082P04LogDown q11EdgeS002G030082P04LogUp q11EdgeS002G030082P04LogY q11EdgeS002G030082P04LogH0 q11EdgeS002G030082P04LogP6 q11EdgeS002G030082P04LogPositive
    q11EdgeS002G030082P04LogDown_exact q11EdgeS002G030082P04LogUp_exact q11EdgeS002G030082P04LogY_exact q11EdgeS002G030082P04LogH0_exact q11EdgeS002G030082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P04LogDown = N3.frac (747836880933) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082P04LogUp = N3.frac (373918440467) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G030082P04LogY = N3.frac (-351674746843) (1847348508709) := rfl
  have hBridge7 : q11EdgeS002G030082P04LogH0 = N3.frac (231965844154964825932355734185240331638210643592443582020864363648943372997691255517094504564722766207739977504373191162754964) (229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495) := rfl
  have hBridge8 : q11EdgeS002G030082P04LogP6 = N3.frac (3578443808601621741978392275815557747851405931544860132907257014428118885409547659089357322072016578508239904298594933442245912729853787601) (1579741444374850809207806984175219294063713098702546794690157031704831647987250983392720932676540243331191377204713205676628665091850153272102256081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (747836880933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 747836880932 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1847348508709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1847348508708 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-351674746843 : Int) * 1 < (0 : Int) * 1847348508709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351674746842 rfl
  have hBridge16 : q11EdgeS002G030082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G030082P04LogY) = N3.frac (351674746843) (1847348508709) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-351674746843) (1847348508709))
  have hInt18 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-351674746843 : Int) * (231965844154964825932355734185240331638210643592443582020864363648943372997691255517094504564722766207739977504373191162754964 : Int) * (423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955 : Int) = (-81576529519420046421330764262213794495981091550880696774947581430282452423405594307449036951705386714585631736020956927557896775141578652 : Int) * 1847348508709 * 229136113355438215544448748058442291686647776419546908325076400217172306105160371700877725101914172092282942047198605006813495 := rfl
  have hBridge22 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogH0) = N3.frac (-81576529519420046421330764262213794495981091550880696774947581430282452423405594307449036951705386714585631736020956927557896775141578652) (423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-81576529519420046421330764262213794495981091550880696774947581430282452423405594307449036951705386714585631736020956927557896775141578652 : Int) * (423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955 : Int) = (-163153059038840092842661528524427588991962183101761393549895162860564904846811188614898073903410773429171263472041913855115793550283157304 : Int) * 1 * 423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogH0)) = N3.frac (-163153059038840092842661528524427588991962183101761393549895162860564904846811188614898073903410773429171263472041913855115793550283157304) (423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1579741444374850809207806984175219294063713098702546794690157031704831647987250983392720932676540243331191377204713205676628665091850153272102256081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2918333001411682319174404117896406125241644129319379143951149592240950776779154945615036740265814206387500373063406837512758757752190787156911179464589776709429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351674746843 : Int) * (3578443808601621741978392275815557747851405931544860132907257014428118885409547659089357322072016578508239904298594933442245912729853787601 : Int) * (2918333001411682319174404117896406125241644129319379143951149592240950776779154945615036740265814206387500373063406837512758757752190787156911179464589776709429 : Int) = (1258448320481876071949495769573582902336490408157667275138002944146544707447109999385393004155244846461384302933718920698904265920622801802986367293643 : Int) * 1847348508709 * 1579741444374850809207806984175219294063713098702546794690157031704831647987250983392720932676540243331191377204713205676628665091850153272102256081 := rfl
  have hBridge32 : ((-q11EdgeS002G030082P04LogY) * q11EdgeS002G030082P04LogP6) = N3.frac (1258448320481876071949495769573582902336490408157667275138002944146544707447109999385393004155244846461384302933718920698904265920622801802986367293643) (2918333001411682319174404117896406125241644129319379143951149592240950776779154945615036740265814206387500373063406837512758757752190787156911179464589776709429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1847348508709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-351674746843 : Int) * (-351674746843 : Int) * (3412696512629366248846681 : Int) = (123675127567088138466649 : Int) * 1847348508709 * 1847348508709 := rfl
  have hBridge37 : (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) = N3.frac (123675127567088138466649) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G030082P04LogY ^ 2) = (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogY) := pow_two q11EdgeS002G030082P04LogY
  have hBridge39 : (q11EdgeS002G030082P04LogY ^ 2) = N3.frac (123675127567088138466649) (3412696512629366248846681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3412696512629366248846681 - (123675127567088138466649 : Int) * 1) * (3412696512629366248846681 : Int) = (3289021385062278110380032 : Int) * 1 * 3412696512629366248846681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G030082P04LogY ^ 2)) = N3.frac (3289021385062278110380032) (3412696512629366248846681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2918333001411682319174404117896406125241644129319379143951149592240950776779154945615036740265814206387500373063406837512758757752190787156911179464589776709429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3412696512629366248846681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2812573463492867364308541861299943077401500335928778433645009932103720591096392918748213965974109233653590240523281609463142163148986949607174092397541104549888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3289021385062278110380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1258448320481876071949495769573582902336490408157667275138002944146544707447109999385393004155244846461384302933718920698904265920622801802986367293643 : Int) * 3412696512629366248846681 * (2812573463492867364308541861299943077401500335928778433645009932103720591096392918748213965974109233653590240523281609463142163148986949607174092397541104549888 : Int) = (1258448320481876071949495769573582902336490408157667275138002944146544707447109999385393004155244846461384302933718920698904265920622801802986367293643 : Int) * 2918333001411682319174404117896406125241644129319379143951149592240950776779154945615036740265814206387500373063406837512758757752190787156911179464589776709429 * (3289021385062278110380032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G030082P04LogY) * q11EdgeS002G030082P04LogP6) / ((1 : Rat) - (q11EdgeS002G030082P04LogY ^ 2))) = N3.frac (1258448320481876071949495769573582902336490408157667275138002944146544707447109999385393004155244846461384302933718920698904265920622801802986367293643) (2812573463492867364308541861299943077401500335928778433645009932103720591096392918748213965974109233653590240523281609463142163148986949607174092397541104549888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2812573463492867364308541861299943077401500335928778433645009932103720591096392918748213965974109233653590240523281609463142163148986949607174092397541104549888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1406286731746433682154270930649971538700750167964389216822504966051860295548196459374106982987054616826795120261640804731571081574493474803587046198770552274944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1258448320481876071949495769573582902336490408157667275138002944146544707447109999385393004155244846461384302933718920698904265920622801802986367293643 : Int) * (1406286731746433682154270930649971538700750167964389216822504966051860295548196459374106982987054616826795120261640804731571081574493474803587046198770552274944 : Int) = (1258448320481876071949495769573582902336490408157667275138002944146544707447109999385393004155244846461384302933718920698904265920622801802986367293643 : Int) * 1 * 2812573463492867364308541861299943077401500335928778433645009932103720591096392918748213965974109233653590240523281609463142163148986949607174092397541104549888 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G030082P04LogY) * q11EdgeS002G030082P04LogP6) / ((1 : Rat) - (q11EdgeS002G030082P04LogY ^ 2)))) = N3.frac (1258448320481876071949495769573582902336490408157667275138002944146544707447109999385393004155244846461384302933718920698904265920622801802986367293643) (1406286731746433682154270930649971538700750167964389216822504966051860295548196459374106982987054616826795120261640804731571081574493474803587046198770552274944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G030082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G030082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G030082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G030082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((373918440467 : Int) * 1099511627776 - (747836880933 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G030082P04LogUp - q11EdgeS002G030082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (747836880933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (747836880933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (747836880933 : Int) = (1 : Int) * 1099511627776 * (747836880933 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G030082P04LogUp - q11EdgeS002G030082P04LogDown) / q11EdgeS002G030082P04LogDown) = N3.frac (1) (747836880933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1406286731746433682154270930649971538700750167964389216822504966051860295548196459374106982987054616826795120261640804731571081574493474803587046198770552274944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-163153059038840092842661528524427588991962183101761393549895162860564904846811188614898073903410773429171263472041913855115793550283157304 : Int) * 1406286731746433682154270930649971538700750167964389216822504966051860295548196459374106982987054616826795120261640804731571081574493474803587046198770552274944 - (1258448320481876071949495769573582902336490408157667275138002944146544707447109999385393004155244846461384302933718920698904265920622801802986367293643 : Int) * 423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955) * (232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760 : Int) = (-89435650243822885408602879961790768747632678621429305680656977862143484546897223853787106054616708646444692788042278732228498327588009749873451680197254649543383 : Int) * 423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955 * 1406286731746433682154270930649971538700750167964389216822504966051860295548196459374106982987054616826795120261640804731571081574493474803587046198770552274944 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P04LogY) * q11EdgeS002G030082P04LogP6) / ((1 : Rat) - (q11EdgeS002G030082P04LogY ^ 2))))) = N3.frac (-89435650243822885408602879961790768747632678621429305680656977862143484546897223853787106054616708646444692788042278732228498327588009749873451680197254649543383) (232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G030082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (22128802369896083598657102924084215534746530314838811948367435397964186550660363750145688266073609521524543270413468626089976163844244322070299398688997376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-89435650243822885408602879961790768747632678621429305680656977862143484546897223853787106054616708646444692788042278732228498327588009749873451680197254649543383 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760) * (22128802369896083598657102924084215534746530314838811948367435397964186550660363750145688266073609521524543270413468626089976163844244322070299398688997376000000000000000000000 : Int) = (22147785682860787021110178265126973095366774942242278204010453543073295063446489434540241516396514004956053340397890871189878787868312328680467322290621122246954700092839445209 : Int) * 232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P04LogY) * q11EdgeS002G030082P04LogP6) / ((1 : Rat) - (q11EdgeS002G030082P04LogY ^ 2))))) + ((q11EdgeS002G030082P04LogK : Rat) * L2.lo)) = N3.frac (22147785682860787021110178265126973095366774942242278204010453543073295063446489434540241516396514004956053340397890871189878787868312328680467322290621122246954700092839445209) (22128802369896083598657102924084215534746530314838811948367435397964186550660363750145688266073609521524543270413468626089976163844244322070299398688997376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1406286731746433682154270930649971538700750167964389216822504966051860295548196459374106982987054616826795120261640804731571081574493474803587046198770552274944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-163153059038840092842661528524427588991962183101761393549895162860564904846811188614898073903410773429171263472041913855115793550283157304 : Int) * 1406286731746433682154270930649971538700750167964389216822504966051860295548196459374106982987054616826795120261640804731571081574493474803587046198770552274944 + (1258448320481876071949495769573582902336490408157667275138002944146544707447109999385393004155244846461384302933718920698904265920622801802986367293643 : Int) * 423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955) * (232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760 : Int) = (-89435649828534939649583776218457164788350320850387470988626777066602512978537470396240806257437017275213893455785458764101254496949601996067927085211753442641193 : Int) * 423294257298545165541225497229245426724865158096000836611801424929683303416262468790900591293377600855991279318171414450482050772346227955 * 1406286731746433682154270930649971538700750167964389216822504966051860295548196459374106982987054616826795120261640804731571081574493474803587046198770552274944 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P04LogY) * q11EdgeS002G030082P04LogP6) / ((1 : Rat) - (q11EdgeS002G030082P04LogY ^ 2))))) = N3.frac (-89435649828534939649583776218457164788350320850387470988626777066602512978537470396240806257437017275213893455785458764101254496949601996067927085211753442641193) (232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747836880933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-89435649828534939649583776218457164788350320850387470988626777066602512978537470396240806257437017275213893455785458764101254496949601996067927085211753442641193 : Int) * 747836880933 + (1 : Int) * 232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760) * (232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760 : Int) = (-89435649828224661677670071976216572634688719105740497506978616090109913244313395492721217158256790936740571789727999709111132273404107430606211699141449705522473 : Int) * 232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760 * 747836880933 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P04LogY) * q11EdgeS002G030082P04LogP6) / ((1 : Rat) - (q11EdgeS002G030082P04LogY ^ 2))))) + ((q11EdgeS002G030082P04LogUp - q11EdgeS002G030082P04LogDown) / q11EdgeS002G030082P04LogDown)) = N3.frac (-89435649828224661677670071976216572634688719105740497506978616090109913244313395492721217158256790936740571789727999709111132273404107430606211699141449705522473) (232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G030082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (22128802369896083598657102924084215534746530314838811948367435397964186550660363750145688266073609521524543270413468626089976163844244322070299398688997376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-89435649828224661677670071976216572634688719105740497506978616090109913244313395492721217158256790936740571789727999709111132273404107430606211699141449705522473 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760) * (22128802369896083598657102924084215534746530314838811948367435397964186550660363750145688266073609521524543270413468626089976163844244322070299398688997376000000000000000000000 : Int) = (22147785722495322212779345078696091521504209798924416530793596522453122538434974293993729179082940410032802789431628725829905685667827460137668177352666008903343338135822908711 : Int) * 232037310738161557555454703557245303885623777714124220775713319398556948765452415796727652192864011776421194843170732780709228459791423342591862622797141125365760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P04LogY) * q11EdgeS002G030082P04LogP6) / ((1 : Rat) - (q11EdgeS002G030082P04LogY ^ 2))))) + ((q11EdgeS002G030082P04LogUp - q11EdgeS002G030082P04LogDown) / q11EdgeS002G030082P04LogDown)) + ((q11EdgeS002G030082P04LogK : Rat) * L2.hi)) = N3.frac (22147785722495322212779345078696091521504209798924416530793596522453122538434974293993729179082940410032802789431628725829905685667827460137668177352666008903343338135822908711) (22128802369896083598657102924084215534746530314838811948367435397964186550660363750145688266073609521524543270413468626089976163844244322070299398688997376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22128802369896083598657102924084215534746530314838811948367435397964186550660363750145688266073609521524543270413468626089976163844244322070299398688997376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1100454849780 : Int) * 22128802369896083598657102924084215534746530314838811948367435397964186550660363750145688266073609521524543270413468626089976163844244322070299398688997376000000000000000000000 ≤ (22147785682860787021110178265126973095366774942242278204010453543073295063446489434540241516396514004956053340397890871189878787868312328680467322290621122246954700092839445209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20948971210782170878199733051844612500094783903824349354011756459147844377395913912563071009542198419603675886606659878223336875940492324211902714942871678011796723568354525184 rfl
  have hInt115 : (22147785682860787021110178265126973095366774942242278204010453543073295063446489434540241516396514004956053340397890871189878787868312328680467322290621122246954700092839445209 : Int) * 1099511627776 < ((1100454849780 : Int)+1) * 22128802369896083598657102924084215534746530314838811948367435397964186550660363750145688266073609521524543270413468626089976163844244322070299398688997376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1179831159113912720457369872239603034651746411014462594355678938816342173264449837582617256531411101920867383806808747866639287903751997858396683746125697988203276431645474815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P04LogY) * q11EdgeS002G030082P04LogP6) / ((1 : Rat) - (q11EdgeS002G030082P04LogY ^ 2))))) + ((q11EdgeS002G030082P04LogK : Rat) * L2.lo))) = N3.frac (1100454849780) 1099511627776 := root129_rdn_cert (1100454849780 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22128802369896083598657102924084215534746530314838811948367435397964186550660363750145688266073609521524543270413468626089976163844244322070299398688997376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1100454851751 : Int)-1) * 22128802369896083598657102924084215534746530314838811948367435397964186550660363750145688266073609521524543270413468626089976163844244322070299398688997376000000000000000000000 < (22147785722495322212779345078696091521504209798924416530793596522453122538434974293993729179082940410032802789431628725829905685667827460137668177352666008903343338135822908711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5840607252819239180767497613626232609169245977095366085424532472337254250114127886243500550896177934249692068999515404938768794828712871570110100361334362324223734102659956735 rfl
  have hInt119 : (22147785722495322212779345078696091521504209798924416530793596522453122538434974293993729179082940410032802789431628725829905685667827460137668177352666008903343338135822908711 : Int) * 1099511627776 ≤ (1100454851751 : Int) * 22128802369896083598657102924084215534746530314838811948367435397964186550660363750145688266073609521524543270413468626089976163844244322070299398688997376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16288195117076844417889605310457982925577284337743445862942902925626932300546235863902187715177431587274851201413953221151207369015531450500189298327663013675776265897340043264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P04LogY) * q11EdgeS002G030082P04LogP6) / ((1 : Rat) - (q11EdgeS002G030082P04LogY ^ 2))))) + ((q11EdgeS002G030082P04LogUp - q11EdgeS002G030082P04LogDown) / q11EdgeS002G030082P04LogDown)) + ((q11EdgeS002G030082P04LogK : Rat) * L2.hi))) = N3.frac (1100454851751) 1099511627776 := root129_rup_cert (1100454851751 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G030082P04LogPositive.lo = N3.frac (275113712445) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G030082P04LogPositive.hi = N3.frac (1100454851751) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1100454849780 : Int) * 274877906944 = (275113712445 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082P04LogY) * q11EdgeS002G030082P04LogP6) / ((1 : Rat) - (q11EdgeS002G030082P04LogY ^ 2))))) + ((q11EdgeS002G030082P04LogK : Rat) * L2.lo))) = q11EdgeS002G030082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1100454851751 : Int) * 1099511627776 = (1100454851751 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G030082P04LogY * q11EdgeS002G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082P04LogY) * q11EdgeS002G030082P04LogP6) / ((1 : Rat) - (q11EdgeS002G030082P04LogY ^ 2))))) + ((q11EdgeS002G030082P04LogUp - q11EdgeS002G030082P04LogDown) / q11EdgeS002G030082P04LogDown)) + ((q11EdgeS002G030082P04LogK : Rat) * L2.hi))) = q11EdgeS002G030082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G030082P04LogValue : QI := ⟨((275113712445 : Rat) / 274877906944), ((1100454851751 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082P04LogValue_exact : logI q11EdgeS002G030082P04LogArgument = q11EdgeS002G030082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082P04LogArgument q11EdgeS002G030082P04LogK q11EdgeS002G030082P04LogPositive q11EdgeS002G030082P04LogValue q11EdgeS002G030082P04LogK_exact q11EdgeS002G030082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P04LogArgument = N3.frac (269534042229711783539028609483244674995561) (99071007685206487618886951142414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt7 : (0 : Int) * 99071007685206487618886951142414025000000 < (269534042229711783539028609483244674995561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269534042229711783539028609483244674995560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P04LogPositive.lo = N3.frac (275113712445) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G030082P04LogPositive.hi = N3.frac (1100454851751) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G030082P04LogValue.lo = N3.frac (275113712445) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G030082P04LogValue.hi = N3.frac (1100454851751) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (275113712445 : Int) * 274877906944 = (275113712445 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G030082P04LogPositive.lo = q11EdgeS002G030082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1100454851751 : Int) * 1099511627776 = (1100454851751 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G030082P04LogPositive.hi = q11EdgeS002G030082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082P04AtanMagnitude : Rat := ((5104897260850430231 : Rat) / 601946537500000000)
def q11EdgeS002G030082P04AtanReduced : Rat := ((601946537500000000 : Rat) / 5104897260850430231)
def q11EdgeS002G030082P04AtanRatio : Rat := ((601946537500000000 : Rat) / 5104897260850430231)
def q11EdgeS002G030082P04AtanDown : Rat := ((64824734315 : Rat) / 549755813888)
def q11EdgeS002G030082P04AtanUp : Rat := ((129649468631 : Rat) / 1099511627776)
def q11EdgeS002G030082P04AtanIndex : Nat := 0
theorem q11EdgeS002G030082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082P04AtanArgument = q11EdgeS002G030082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082P04AtanArgument = N3.frac (5104897260850430231) (601946537500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (601946537500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601946537499999999 rfl
  have hInt5 : (0 : Int) * 601946537500000000 ≤ (5104897260850430231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5104897260850430231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082P04AtanMagnitude = N3.frac (5104897260850430231) (601946537500000000) := rfl
  have hInt8 : (601946537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (601946537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5104897260850430231 : Int) * 601946537500000000 = (5104897260850430231 : Int) * 601946537500000000 := rfl
  have hBridge11 : q11EdgeS002G030082P04AtanArgument = q11EdgeS002G030082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082P04AtanMagnitude = q11EdgeS002G030082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G030082P04AtanMagnitude = N3.frac (5104897260850430231) (601946537500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (601946537500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601946537499999999 rfl
  have hInt5 : (1 : Int) * 601946537500000000 < (5104897260850430231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4502950723350430230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (601946537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5104897260850430231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5104897260850430231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 601946537500000000 * (5104897260850430231 : Int) = (601946537500000000 : Int) * 1 * (5104897260850430231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082P04AtanMagnitude) = N3.frac (601946537500000000) (5104897260850430231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082P04AtanReduced = N3.frac (601946537500000000) (5104897260850430231) := rfl
  have hInt14 : (5104897260850430231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5104897260850430231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (601946537500000000 : Int) * 5104897260850430231 = (601946537500000000 : Int) * 5104897260850430231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082P04AtanMagnitude) = q11EdgeS002G030082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082P04AtanIndex_exact : atIdx q11EdgeS002G030082P04AtanReduced = q11EdgeS002G030082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G030082P04AtanReduced = N3.frac (601946537500000000) (5104897260850430231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5104897260850430231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5104897260850430230 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (601946537500000000 : Int) * 8 < (1 : Int) * 5104897260850430231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289324960850430230 rfl
  have hBridge13 : q11EdgeS002G030082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G030082P04AtanIndex]
theorem q11EdgeS002G030082P04AtanRatio_exact : (q11EdgeS002G030082P04AtanReduced - (q11EdgeS002G030082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082P04AtanReduced * ((q11EdgeS002G030082P04AtanIndex : Rat) / 4)) = q11EdgeS002G030082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G030082P04AtanReduced = N3.frac (601946537500000000) (5104897260850430231) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G030082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G030082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G030082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5104897260850430231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5104897260850430231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((601946537500000000 : Int) * 1 - (0 : Int) * 5104897260850430231) * (5104897260850430231 : Int) = (601946537500000000 : Int) * 5104897260850430231 * 1 := rfl
  have hBridge16 : (q11EdgeS002G030082P04AtanReduced - ((q11EdgeS002G030082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (601946537500000000) (5104897260850430231) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5104897260850430231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (601946537500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5104897260850430231 * 1 := rfl
  have hBridge22 : (q11EdgeS002G030082P04AtanReduced * ((q11EdgeS002G030082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082P04AtanReduced * ((q11EdgeS002G030082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5104897260850430231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5104897260850430231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (601946537500000000 : Int) * 1 * (5104897260850430231 : Int) = (601946537500000000 : Int) * 5104897260850430231 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P04AtanReduced - ((q11EdgeS002G030082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P04AtanReduced * ((q11EdgeS002G030082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (601946537500000000) (5104897260850430231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082P04AtanRatio = N3.frac (601946537500000000) (5104897260850430231) := rfl
  have hInt35 : (5104897260850430231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5104897260850430231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (601946537500000000 : Int) * 5104897260850430231 = (601946537500000000 : Int) * 5104897260850430231 := rfl
  have hBridge38 : ((q11EdgeS002G030082P04AtanReduced - ((q11EdgeS002G030082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P04AtanReduced * ((q11EdgeS002G030082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082P04AtanDown_exact : rdn q11EdgeS002G030082P04AtanRatio = q11EdgeS002G030082P04AtanDown := by
  have hBridge1 : q11EdgeS002G030082P04AtanRatio = N3.frac (601946537500000000) (5104897260850430231) := rfl
  have hInt2 : 0 < (5104897260850430231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (129649468630 : Int) * 5104897260850430231 ≤ (601946537500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751244243961846470 rfl
  have hInt4 : (601946537500000000 : Int) * 1099511627776 < ((129649468630 : Int)+1) * 5104897260850430231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4353653016888583760 rfl
  have hBridge5 : (rdn q11EdgeS002G030082P04AtanRatio) = N3.frac (129649468630) 1099511627776 := root129_rdn_cert (129649468630 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129649468630 : Int) * 549755813888 = (64824734315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082P04AtanRatio) = q11EdgeS002G030082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082P04AtanUp_exact : rup q11EdgeS002G030082P04AtanRatio = q11EdgeS002G030082P04AtanUp := by
  have hBridge1 : q11EdgeS002G030082P04AtanRatio = N3.frac (601946537500000000) (5104897260850430231) := rfl
  have hInt2 : 0 < (5104897260850430231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((129649468631 : Int)-1) * 5104897260850430231 < (601946537500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751244243961846469 rfl
  have hInt4 : (601946537500000000 : Int) * 1099511627776 ≤ (129649468631 : Int) * 5104897260850430231 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4353653016888583761 rfl
  have hBridge5 : (rup q11EdgeS002G030082P04AtanRatio) = N3.frac (129649468631) 1099511627776 := root129_rup_cert (129649468631 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P04AtanUp = N3.frac (129649468631) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129649468631 : Int) * 1099511627776 = (129649468631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082P04AtanRatio) = q11EdgeS002G030082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082P04AtanH0 : Rat := ((158138663381119309825746672111797535400423377904967644930368064398622304295603674670351607117658025049490079268827385387 : Rat) / (63 * 2 ^ 390))
def q11EdgeS002G030082P04AtanH1 : Rat := ((173770305602420497915625048024412921875902999610267142460467614821462017167261474441005948795901 : Rat) / (63 * 2 ^ 312))
def q11EdgeS002G030082P04AtanH2 : Rat := ((1722151530764823834824339128483667179966702412051039212452185755308424967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS002G030082P04AtanH3 : Rat := ((813305451344248708233366435685298468448820404749 : Rat) / (63 * 2 ^ 156))
def q11EdgeS002G030082P04AtanH4 : Rat := ((298793253484467016706269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G030082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P04AtanP1 : Rat := ((4202246179010338519225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G030082P04AtanP2 : Rat := ((17658872949006990046819655467529765694600625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G030082P04AtanP3 : Rat := ((74206931375593652366014069501781845117059690183155249040259515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G030082P04AtanP4 : Rat := ((311835793829170829298391763694877195528898548564586649425655061016909432676278250390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G030082P04AtanP5 : Rat := ((1310410773097288816506974058816379233296090954704169783950781099959584987909489887864616709564987840322265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G030082P04AtanP6 : Rat := ((5506668664182065631396177298738085744387097207490381946426983064869622316724113895238747690834654338224796719453359848359619140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G030082P04AtanH6_exact : hsum (-q11EdgeS002G030082P04AtanDown ^ 2) 6 0 = q11EdgeS002G030082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge8 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (-4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082P04AtanH5_exact : hsum (-q11EdgeS002G030082P04AtanDown ^ 2) 5 1 = q11EdgeS002G030082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge8 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (-4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4202246179010338519225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH6)) = q11EdgeS002G030082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P04AtanDown ^ 2) 5 0 q11EdgeS002G030082P04AtanH6 q11EdgeS002G030082P04AtanH5 q11EdgeS002G030082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c002e28b013e4d3b : q11EdgeS002G030082P04AtanH4 = N3.frac (298793253484467016706269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanH4_exact : hsum (-q11EdgeS002G030082P04AtanDown ^ 2) 4 2 = q11EdgeS002G030082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge8 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (-4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P04AtanH4 = N3.frac (298793253484467016706269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c002e28b013e4d3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4202246179010338519225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-382022379910030774475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH5) = N3.frac (-382022379910030774475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-382022379910030774475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (298793253484467016706269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH5)) = N3.frac (298793253484467016706269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (298793253484467016706269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (298793253484467016706269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH5)) = q11EdgeS002G030082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P04AtanDown ^ 2) 4 1 q11EdgeS002G030082P04AtanH5 q11EdgeS002G030082P04AtanH4 q11EdgeS002G030082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c3f3fa0aa70a58f3 : q11EdgeS002G030082P04AtanH3 = N3.frac (813305451344248708233366435685298468448820404749) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanH3_exact : hsum (-q11EdgeS002G030082P04AtanDown ^ 2) 3 3 = q11EdgeS002G030082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge8 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (-4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P04AtanH3 = N3.frac (813305451344248708233366435685298468448820404749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c3f3fa0aa70a58f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P04AtanH4 = N3.frac (298793253484467016706269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c002e28b013e4d3b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4202246179010338519225 : Int) * (298793253484467016706269 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-1255602807769169036600897531087247158234521525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH4) = N3.frac (-1255602807769169036600897531087247158234521525) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-1255602807769169036600897531087247158234521525 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (813305451344248708233366435685298468448820404749 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH4)) = N3.frac (813305451344248708233366435685298468448820404749) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (813305451344248708233366435685298468448820404749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (813305451344248708233366435685298468448820404749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH4)) = q11EdgeS002G030082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P04AtanDown ^ 2) 3 2 q11EdgeS002G030082P04AtanH4 q11EdgeS002G030082P04AtanH3 q11EdgeS002G030082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9c7ea2f720df7969 : q11EdgeS002G030082P04AtanH2 = N3.frac (1722151530764823834824339128483667179966702412051039212452185755308424967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanH2_exact : hsum (-q11EdgeS002G030082P04AtanDown ^ 2) 2 4 = q11EdgeS002G030082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge8 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (-4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P04AtanH2 = N3.frac (1722151530764823834824339128483667179966702412051039212452185755308424967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c7ea2f720df7969
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P04AtanH3 = N3.frac (813305451344248708233366435685298468448820404749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c3f3fa0aa70a58f3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4202246179010338519225 : Int) * (813305451344248708233366435685298468448820404749 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-3417709725279647921843869762028646810195409787179639889754069817799525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH3) = N3.frac (-3417709725279647921843869762028646810195409787179639889754069817799525) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-3417709725279647921843869762028646810195409787179639889754069817799525 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1722151530764823834824339128483667179966702412051039212452185755308424967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH3)) = N3.frac (1722151530764823834824339128483667179966702412051039212452185755308424967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1722151530764823834824339128483667179966702412051039212452185755308424967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1722151530764823834824339128483667179966702412051039212452185755308424967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH3)) = q11EdgeS002G030082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P04AtanDown ^ 2) 2 3 q11EdgeS002G030082P04AtanH3 q11EdgeS002G030082P04AtanH2 q11EdgeS002G030082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_24beedd810f904b0 : q11EdgeS002G030082P04AtanH1 = N3.frac (173770305602420497915625048024412921875902999610267142460467614821462017167261474441005948795901) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanH1_exact : hsum (-q11EdgeS002G030082P04AtanDown ^ 2) 1 5 = q11EdgeS002G030082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge8 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (-4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P04AtanH1 = N3.frac (173770305602420497915625048024412921875902999610267142460467614821462017167261474441005948795901) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24beedd810f904b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P04AtanH2 = N3.frac (1722151530764823834824339128483667179966702412051039212452185755308424967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c7ea2f720df7969
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4202246179010338519225 : Int) * (1722151530764823834824339128483667179966702412051039212452185755308424967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-1447380937966657280841576309808150025100105739302030074250642070204444713181695678065159898115 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH2) = N3.frac (-1447380937966657280841576309808150025100105739302030074250642070204444713181695678065159898115) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-1447380937966657280841576309808150025100105739302030074250642070204444713181695678065159898115 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (173770305602420497915625048024412921875902999610267142460467614821462017167261474441005948795901 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH2)) = N3.frac (173770305602420497915625048024412921875902999610267142460467614821462017167261474441005948795901) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (173770305602420497915625048024412921875902999610267142460467614821462017167261474441005948795901 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (173770305602420497915625048024412921875902999610267142460467614821462017167261474441005948795901 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH2)) = q11EdgeS002G030082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P04AtanDown ^ 2) 1 4 q11EdgeS002G030082P04AtanH2 q11EdgeS002G030082P04AtanH1 q11EdgeS002G030082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_63985534517aa53f : q11EdgeS002G030082P04AtanH0 = N3.frac (158138663381119309825746672111797535400423377904967644930368064398622304295603674670351607117658025049490079268827385387) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanH0_exact : hsum (-q11EdgeS002G030082P04AtanDown ^ 2) 0 6 = q11EdgeS002G030082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge8 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (-4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P04AtanH0 = N3.frac (158138663381119309825746672111797535400423377904967644930368064398622304295603674670351607117658025049490079268827385387) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_63985534517aa53f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P04AtanH1 = N3.frac (173770305602420497915625048024412921875902999610267142460467614821462017167261474441005948795901) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24beedd810f904b0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4202246179010338519225 : Int) * (173770305602420497915625048024412921875902999610267142460467614821462017167261474441005948795901 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-730225602743230358162417571981515461658130833549036034799454607296445887073078514870714422037954814242244788089696725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH1) = N3.frac (-730225602743230358162417571981515461658130833549036034799454607296445887073078514870714422037954814242244788089696725) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-730225602743230358162417571981515461658130833549036034799454607296445887073078514870714422037954814242244788089696725 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158138663381119309825746672111797535400423377904967644930368064398622304295603674670351607117658025049490079268827385387 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH1)) = N3.frac (158138663381119309825746672111797535400423377904967644930368064398622304295603674670351607117658025049490079268827385387) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158138663381119309825746672111797535400423377904967644930368064398622304295603674670351607117658025049490079268827385387 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158138663381119309825746672111797535400423377904967644930368064398622304295603674670351607117658025049490079268827385387 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P04AtanDown ^ 2)) * q11EdgeS002G030082P04AtanH1)) = q11EdgeS002G030082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P04AtanDown ^ 2) 0 5 q11EdgeS002G030082P04AtanH1 q11EdgeS002G030082P04AtanH0 q11EdgeS002G030082P04AtanH1_exact hBridge33
theorem q11EdgeS002G030082P04AtanP0_exact : (q11EdgeS002G030082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G030082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_95a574305a2578e1 : q11EdgeS002G030082P04AtanP1 = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanP1_exact : (q11EdgeS002G030082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G030082P04AtanP1 = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_95a574305a2578e1
  have hBridge2 : q11EdgeS002G030082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge10 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4202246179010338519225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P04AtanP0 * (q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4202246179010338519225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4202246179010338519225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P04AtanP0 * (q11EdgeS002G030082P04AtanDown ^ 2)) = q11EdgeS002G030082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P04AtanDown ^ 2) 0 q11EdgeS002G030082P04AtanP0 q11EdgeS002G030082P04AtanP1 q11EdgeS002G030082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ad22bfabc1445013 : q11EdgeS002G030082P04AtanP2 = N3.frac (17658872949006990046819655467529765694600625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanP2_exact : (q11EdgeS002G030082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G030082P04AtanP2 = N3.frac (17658872949006990046819655467529765694600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ad22bfabc1445013
  have hBridge2 : q11EdgeS002G030082P04AtanP1 = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_95a574305a2578e1
  have hBridge3 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge10 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4202246179010338519225 : Int) * (4202246179010338519225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (17658872949006990046819655467529765694600625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P04AtanP1 * (q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (17658872949006990046819655467529765694600625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17658872949006990046819655467529765694600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (17658872949006990046819655467529765694600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P04AtanP1 * (q11EdgeS002G030082P04AtanDown ^ 2)) = q11EdgeS002G030082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P04AtanDown ^ 2) 1 q11EdgeS002G030082P04AtanP1 q11EdgeS002G030082P04AtanP2 q11EdgeS002G030082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3318cc906c640a74 : q11EdgeS002G030082P04AtanP3 = N3.frac (74206931375593652366014069501781845117059690183155249040259515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanP3_exact : (q11EdgeS002G030082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G030082P04AtanP3 = N3.frac (74206931375593652366014069501781845117059690183155249040259515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3318cc906c640a74
  have hBridge2 : q11EdgeS002G030082P04AtanP2 = N3.frac (17658872949006990046819655467529765694600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ad22bfabc1445013
  have hBridge3 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge10 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17658872949006990046819655467529765694600625 : Int) * (4202246179010338519225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (74206931375593652366014069501781845117059690183155249040259515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P04AtanP2 * (q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (74206931375593652366014069501781845117059690183155249040259515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74206931375593652366014069501781845117059690183155249040259515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (74206931375593652366014069501781845117059690183155249040259515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P04AtanP2 * (q11EdgeS002G030082P04AtanDown ^ 2)) = q11EdgeS002G030082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P04AtanDown ^ 2) 2 q11EdgeS002G030082P04AtanP2 q11EdgeS002G030082P04AtanP3 q11EdgeS002G030082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8f3bfdf30b746f55 : q11EdgeS002G030082P04AtanP4 = N3.frac (311835793829170829298391763694877195528898548564586649425655061016909432676278250390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanP4_exact : (q11EdgeS002G030082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G030082P04AtanP4 = N3.frac (311835793829170829298391763694877195528898548564586649425655061016909432676278250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8f3bfdf30b746f55
  have hBridge2 : q11EdgeS002G030082P04AtanP3 = N3.frac (74206931375593652366014069501781845117059690183155249040259515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3318cc906c640a74
  have hBridge3 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge10 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74206931375593652366014069501781845117059690183155249040259515625 : Int) * (4202246179010338519225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (311835793829170829298391763694877195528898548564586649425655061016909432676278250390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P04AtanP3 * (q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (311835793829170829298391763694877195528898548564586649425655061016909432676278250390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (311835793829170829298391763694877195528898548564586649425655061016909432676278250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (311835793829170829298391763694877195528898548564586649425655061016909432676278250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P04AtanP3 * (q11EdgeS002G030082P04AtanDown ^ 2)) = q11EdgeS002G030082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P04AtanDown ^ 2) 3 q11EdgeS002G030082P04AtanP3 q11EdgeS002G030082P04AtanP4 q11EdgeS002G030082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_420e905e38ee5ee4 : q11EdgeS002G030082P04AtanP5 = N3.frac (1310410773097288816506974058816379233296090954704169783950781099959584987909489887864616709564987840322265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanP5_exact : (q11EdgeS002G030082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G030082P04AtanP5 = N3.frac (1310410773097288816506974058816379233296090954704169783950781099959584987909489887864616709564987840322265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_420e905e38ee5ee4
  have hBridge2 : q11EdgeS002G030082P04AtanP4 = N3.frac (311835793829170829298391763694877195528898548564586649425655061016909432676278250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8f3bfdf30b746f55
  have hBridge3 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge10 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (311835793829170829298391763694877195528898548564586649425655061016909432676278250390625 : Int) * (4202246179010338519225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1310410773097288816506974058816379233296090954704169783950781099959584987909489887864616709564987840322265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P04AtanP4 * (q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (1310410773097288816506974058816379233296090954704169783950781099959584987909489887864616709564987840322265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1310410773097288816506974058816379233296090954704169783950781099959584987909489887864616709564987840322265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1310410773097288816506974058816379233296090954704169783950781099959584987909489887864616709564987840322265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P04AtanP4 * (q11EdgeS002G030082P04AtanDown ^ 2)) = q11EdgeS002G030082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P04AtanDown ^ 2) 4 q11EdgeS002G030082P04AtanP4 q11EdgeS002G030082P04AtanP5 q11EdgeS002G030082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_260ae47759170830 : q11EdgeS002G030082P04AtanP6 = N3.frac (5506668664182065631396177298738085744387097207490381946426983064869622316724113895238747690834654338224796719453359848359619140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanP6_exact : (q11EdgeS002G030082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G030082P04AtanP6 = N3.frac (5506668664182065631396177298738085744387097207490381946426983064869622316724113895238747690834654338224796719453359848359619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_260ae47759170830
  have hBridge2 : q11EdgeS002G030082P04AtanP5 = N3.frac (1310410773097288816506974058816379233296090954704169783950781099959584987909489887864616709564987840322265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_420e905e38ee5ee4
  have hBridge3 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64824734315 : Int) * (64824734315 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4202246179010338519225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P04AtanDown ^ 2) = (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanDown) := pow_two q11EdgeS002G030082P04AtanDown
  have hBridge10 : (q11EdgeS002G030082P04AtanDown ^ 2) = N3.frac (4202246179010338519225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1310410773097288816506974058816379233296090954704169783950781099959584987909489887864616709564987840322265625 : Int) * (4202246179010338519225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5506668664182065631396177298738085744387097207490381946426983064869622316724113895238747690834654338224796719453359848359619140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P04AtanP5 * (q11EdgeS002G030082P04AtanDown ^ 2)) = N3.frac (5506668664182065631396177298738085744387097207490381946426983064869622316724113895238747690834654338224796719453359848359619140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5506668664182065631396177298738085744387097207490381946426983064869622316724113895238747690834654338224796719453359848359619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5506668664182065631396177298738085744387097207490381946426983064869622316724113895238747690834654338224796719453359848359619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P04AtanP5 * (q11EdgeS002G030082P04AtanDown ^ 2)) = q11EdgeS002G030082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P04AtanDown ^ 2) 5 q11EdgeS002G030082P04AtanP5 q11EdgeS002G030082P04AtanP6 q11EdgeS002G030082P04AtanP5_exact hBridge19
def q11EdgeS002G030082P04AtanSeries : QI := ⟨((40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035 : Rat) / (819 * 2 ^ 507)), ((40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS002G030082P04AtanShifted : QI := ⟨((40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035 : Rat) / (819 * 2 ^ 507)), ((40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS002G030082P04AtanPositive : QI := ⟨((47564590447704287602908010641010806823638758939588351421651926623705562317942212589394975411352325853179836980166540699757836635153230411529429485968001931049452170037611 : Rat) / (78105926513671875 * 2 ^ 507)), ((47564590447738341086122944186950552905009339214625816722255862318452970324892878441069754277339856938524605116182617010012761242296172032061497981561213445486444117309077 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS002G030082P04AtanValue : QI := ⟨((199756909861 : Rat) / 137438953472), ((799027639445 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f5247a171d3eef75 : q11EdgeS002G030082P04AtanSeries.lo = N3.frac (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df0442d54bfde8bf : q11EdgeS002G030082P04AtanSeries.hi = N3.frac (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanSeries_exact : atser q11EdgeS002G030082P04AtanRatio = q11EdgeS002G030082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082P04AtanRatio q11EdgeS002G030082P04AtanDown q11EdgeS002G030082P04AtanUp q11EdgeS002G030082P04AtanH0 q11EdgeS002G030082P04AtanP6 q11EdgeS002G030082P04AtanSeries
    q11EdgeS002G030082P04AtanDown_exact q11EdgeS002G030082P04AtanUp_exact q11EdgeS002G030082P04AtanH0_exact q11EdgeS002G030082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P04AtanDown = N3.frac (64824734315) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G030082P04AtanUp = N3.frac (129649468631) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082P04AtanH0 = N3.frac (158138663381119309825746672111797535400423377904967644930368064398622304295603674670351607117658025049490079268827385387) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_63985534517aa53f
  have hBridge7 : q11EdgeS002G030082P04AtanP6 = N3.frac (5506668664182065631396177298738085744387097207490381946426983064869622316724113895238747690834654338224796719453359848359619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_260ae47759170830
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (64824734315 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64824734315 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G030082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (64824734315 : Int) * (158138663381119309825746672111797535400423377904967644930368064398622304295603674670351607117658025049490079268827385387 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (10251296838610278846770196966142695209404252611204368901282366449801501127995591433043238139035444418860809114830024719308388454905 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanH0) = N3.frac (10251296838610278846770196966142695209404252611204368901282366449801501127995591433043238139035444418860809114830024719308388454905) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64824734315 : Int) * (5506668664182065631396177298738085744387097207490381946426983064869622316724113895238747690834654338224796719453359848359619140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (356968333116338361343149915897330793151582578989642437595001740727177676796035464412651562551676228070284596083447644204000999365604248046875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanP6) = N3.frac (356968333116338361343149915897330793151582578989642437595001740727177676796035464412651562551676228070284596083447644204000999365604248046875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (356968333116338361343149915897330793151582578989642437595001740727177676796035464412651562551676228070284596083447644204000999365604248046875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (356968333116338361343149915897330793151582578989642437595001740727177676796035464412651562551676228070284596083447644204000999365604248046875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanP6) / (13 : Rat)) = N3.frac (356968333116338361343149915897330793151582578989642437595001740727177676796035464412651562551676228070284596083447644204000999365604248046875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((10251296838610278846770196966142695209404252611204368901282366449801501127995591433043238139035444418860809114830024719308388454905 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (356968333116338361343149915897330793151582578989642437595001740727177676796035464412651562551676228070284596083447644204000999365604248046875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanH0) - ((q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanP6) / (13 : Rat))) = N3.frac (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((10251296838610278846770196966142695209404252611204368901282366449801501127995591433043238139035444418860809114830024719308388454905 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (356968333116338361343149915897330793151582578989642437595001740727177676796035464412651562551676228070284596083447644204000999365604248046875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (40277436656394300954743912974400176707661612097959922442950782416575847806464221263800812676368577472646205209217399294936282676019898658941863070630181285 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanH0) + ((q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanP6) / (13 : Rat))) = N3.frac (40277436656394300954743912974400176707661612097959922442950782416575847806464221263800812676368577472646205209217399294936282676019898658941863070630181285) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((129649468631 : Int) * 549755813888 - (64824734315 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G030082P04AtanUp - q11EdgeS002G030082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((40277436656394300954743912974400176707661612097959922442950782416575847806464221263800812676368577472646205209217399294936282676019898658941863070630181285 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanH0) + ((q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P04AtanUp - q11EdgeS002G030082P04AtanDown)) = N3.frac (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G030082P04AtanSeries.lo = N3.frac (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5247a171d3eef75
  have hBridge52 : q11EdgeS002G030082P04AtanSeries.hi = N3.frac (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df0442d54bfde8bf
  have hInt53 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanH0) - ((q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanP6) / (13 : Rat))) = q11EdgeS002G030082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanH0) + ((q11EdgeS002G030082P04AtanDown * q11EdgeS002G030082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P04AtanUp - q11EdgeS002G030082P04AtanDown)) = q11EdgeS002G030082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9e7c4a57149e13db : q11EdgeS002G030082P04AtanShifted.lo = N3.frac (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4156093ca140643 : q11EdgeS002G030082P04AtanShifted.hi = N3.frac (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanShifted_exact : atanS q11EdgeS002G030082P04AtanReduced = q11EdgeS002G030082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082P04AtanReduced q11EdgeS002G030082P04AtanRatio q11EdgeS002G030082P04AtanIndex q11EdgeS002G030082P04AtanSeries q11EdgeS002G030082P04AtanShifted
    q11EdgeS002G030082P04AtanIndex_exact q11EdgeS002G030082P04AtanRatio_exact q11EdgeS002G030082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P04AtanSeries.lo = N3.frac (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5247a171d3eef75
  have hBridge5 : q11EdgeS002G030082P04AtanSeries.hi = N3.frac (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df0442d54bfde8bf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G030082P04AtanSeries.lo) = N3.frac (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G030082P04AtanSeries.hi) = N3.frac (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G030082P04AtanShifted.lo = N3.frac (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e7c4a57149e13db
  have hBridge17 : q11EdgeS002G030082P04AtanShifted.hi = N3.frac (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4156093ca140643
  have hInt18 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G030082P04AtanSeries.lo) = q11EdgeS002G030082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G030082P04AtanSeries.hi) = q11EdgeS002G030082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G030082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_212910e5b644013e : q11EdgeS002G030082P04AtanPositive.lo = N3.frac (47564590447704287602908010641010806823638758939588351421651926623705562317942212589394975411352325853179836980166540699757836635153230411529429485968001931049452170037611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c15094aedb11b394 : q11EdgeS002G030082P04AtanPositive.hi = N3.frac (47564590447738341086122944186950552905009339214625816722255862318452970324892878441069754277339856938524605116182617010012761242296172032061497981561213445486444117309077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P04AtanPositive_exact : atanP q11EdgeS002G030082P04AtanMagnitude = q11EdgeS002G030082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082P04AtanMagnitude q11EdgeS002G030082P04AtanReduced q11EdgeS002G030082P04AtanShifted q11EdgeS002G030082P04AtanPositive
    q11EdgeS002G030082P04AtanReduced_exact q11EdgeS002G030082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P04AtanMagnitude = N3.frac (5104897260850430231) (601946537500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (601946537500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601946537499999999 rfl
  have hInt7 : (1 : Int) * 601946537500000000 < (5104897260850430231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4502950723350430230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082P04AtanShifted.lo = N3.frac (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e7c4a57149e13db
  have hBridge24 : q11EdgeS002G030082P04AtanShifted.hi = N3.frac (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4156093ca140643
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (40277436656706399595211295498509249965864810731310520816832937125139525730040048833880571958946523114541835082798929843836237757093064173111948166536657317 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (47564590447704287602908010641010806823638758939588351421651926623705562317942212589394975411352325853179836980166540699757836635153230411529429485968001931049452170037611 : Int) * 100000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P04AtanShifted.hi) = N3.frac (47564590447704287602908010641010806823638758939588351421651926623705562317942212589394975411352325853179836980166540699757836635153230411529429485968001931049452170037611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (40277436656349322944771254340870939818258548418022823037998087469438877587132596876524512207852583375764694004480543435829768272850194533021796935376275035 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (47564590447738341086122944186950552905009339214625816722255862318452970324892878441069754277339856938524605116182617010012761242296172032061497981561213445486444117309077 : Int) * 200000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P04AtanShifted.lo) = N3.frac (47564590447738341086122944186950552905009339214625816722255862318452970324892878441069754277339856938524605116182617010012761242296172032061497981561213445486444117309077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082P04AtanPositive.lo = N3.frac (47564590447704287602908010641010806823638758939588351421651926623705562317942212589394975411352325853179836980166540699757836635153230411529429485968001931049452170037611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_212910e5b644013e
  have hBridge46 : q11EdgeS002G030082P04AtanPositive.hi = N3.frac (47564590447738341086122944186950552905009339214625816722255862318452970324892878441069754277339856938524605116182617010012761242296172032061497981561213445486444117309077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c15094aedb11b394
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (47564590447704287602908010641010806823638758939588351421651926623705562317942212589394975411352325853179836980166540699757836635153230411529429485968001931049452170037611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (47564590447704287602908010641010806823638758939588351421651926623705562317942212589394975411352325853179836980166540699757836635153230411529429485968001931049452170037611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P04AtanShifted.hi) = q11EdgeS002G030082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (47564590447738341086122944186950552905009339214625816722255862318452970324892878441069754277339856938524605116182617010012761242296172032061497981561213445486444117309077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (47564590447738341086122944186950552905009339214625816722255862318452970324892878441069754277339856938524605116182617010012761242296172032061497981561213445486444117309077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P04AtanShifted.lo) = q11EdgeS002G030082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082P04AtanValue_exact : atanI q11EdgeS002G030082P04AtanArgument = q11EdgeS002G030082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082P04AtanArgument q11EdgeS002G030082P04AtanMagnitude q11EdgeS002G030082P04AtanPositive q11EdgeS002G030082P04AtanValue
    q11EdgeS002G030082P04AtanMagnitude_exact q11EdgeS002G030082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P04AtanArgument = N3.frac (5104897260850430231) (601946537500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (601946537500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601946537499999999 rfl
  have hInt7 : (0 : Int) * 601946537500000000 ≤ (5104897260850430231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5104897260850430231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P04AtanPositive.lo = N3.frac (47564590447704287602908010641010806823638758939588351421651926623705562317942212589394975411352325853179836980166540699757836635153230411529429485968001931049452170037611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_212910e5b644013e
  have hBridge10 : q11EdgeS002G030082P04AtanPositive.hi = N3.frac (47564590447738341086122944186950552905009339214625816722255862318452970324892878441069754277339856938524605116182617010012761242296172032061497981561213445486444117309077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c15094aedb11b394
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1598055278888 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (47564590447704287602908010641010806823638758939588351421651926623705562317942212589394975411352325853179836980166540699757836635153230411529429485968001931049452170037611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26328541960995056118666569060178794376269792596220449580275142416311292512806896844594450108988541888539353451600752973193781128257658550875430586532871431109205752283136 rfl
  have hInt13 : (47564590447704287602908010641010806823638758939588351421651926623705562317942212589394975411352325853179836980166540699757836635153230411529429485968001931049452170037611 : Int) * 1099511627776 < ((1598055278888 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6397372441677553641352991019188926640153911452964975988411571822833404499588470104250742830646657143523344232731176935943779090383456401647470586510328568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS002G030082P04AtanPositive.lo) = N3.frac (1598055278888) 1099511627776 := root129_rdn_cert (1598055278888 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1598055278890 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (47564590447738341086122944186950552905009339214625816722255862318452970324892878441069754277339856938524605116182617010012761242296172032061497981561213445486444117309077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31044828319416723126524898524695140643967340599185515615340459056309128202405016602542922536179334252810091360292979383949278809770478396372004387572811564562749170122751 rfl
  have hInt17 : (47564590447738341086122944186950552905009339214625816722255862318452970324892878441069754277339856938524605116182617010012761242296172032061497981561213445486444117309077 : Int) * 1099511627776 ≤ (1598055278890 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1681086083255886633494661554672580372456363449999909953346255182835568809990350346302270403455864779252606324038950525188281408870636556150896785470388435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS002G030082P04AtanPositive.hi) = N3.frac (1598055278890) 1099511627776 := root129_rup_cert (1598055278890 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082P04AtanValue.lo = N3.frac (199756909861) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G030082P04AtanValue.hi = N3.frac (799027639445) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1598055278888 : Int) * 137438953472 = (199756909861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082P04AtanPositive.lo) = q11EdgeS002G030082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1598055278890 : Int) * 549755813888 = (799027639445 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082P04AtanPositive.hi) = q11EdgeS002G030082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082P04 : EV := ⟨⟨((-147774756693 : Rat) / 274877906944), ((-147774756289 : Rat) / 274877906944)⟩, ⟨((275113712445 : Rat) / 549755813888), ((1100454851751 : Rat) / 2199023255552)⟩, ⟨((199756909861 : Rat) / 137438953472), ((799027639445 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G030082P04AtU_exact : edge q11EdgeS002G030082P04U q11EdgeS002G030082Y = q11EdgeS002G030082P04 := by
  refine q11Edge082_exact q11EdgeS002G030082P04U q11EdgeS002G030082Y q11EdgeS002G030082P04LogArgument q11EdgeS002G030082P04AtanArgument q11EdgeS002G030082P04LogValue q11EdgeS002G030082P04AtanValue q11EdgeS002G030082P04
    q11EdgeS002G030082P04LogArgument_exact q11EdgeS002G030082P04AtanArgument_exact q11EdgeS002G030082P04LogValue_exact q11EdgeS002G030082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P04U = N3.frac (515594623345893453331) (314755472843930845000) := rfl
  have hBridge5 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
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
  have hInt17 : 0 < (314755472843930845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314755472843930844999 rfl
  have hInt18 : (0 : Int) * 314755472843930845000 ≤ (515594623345893453331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515594623345893453331 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082P04LogValue.lo = N3.frac (275113712445) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G030082P04LogValue.hi = N3.frac (1100454851751) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (275113712445 : Int) * (549755813888 : Int) = (275113712445 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.lo) = N3.frac (275113712445) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1100454851751 : Int) * (2199023255552 : Int) = (1100454851751 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.hi) = N3.frac (1100454851751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082P04AtanValue.lo = N3.frac (199756909861) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G030082P04AtanValue.hi = N3.frac (799027639445) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((275113712445 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-274642101443 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.lo) - (1 : Rat)) = N3.frac (-274642101443) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (173038651149017483694162575360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (515594623345893453331 : Int) * (-274642101443 : Int) * (173038651149017483694162575360000 : Int) = (-141603990848428245887202088256633 : Int) * 314755472843930845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.lo) - (1 : Rat))) = N3.frac (-141603990848428245887202088256633) (173038651149017483694162575360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270372892420339818272129024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (199756909861 : Int) * (270372892420339818272129024 : Int) = (75903381271783651156484375 : Int) * 62951094568786169 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082P04AtanValue.lo) = N3.frac (75903381271783651156484375) (270372892420339818272129024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173038651149017483694162575360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270372892420339818272129024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (173038651149017483694162575360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-141603990848428245887202088256633 : Int) * 270372892420339818272129024 + (75903381271783651156484375 : Int) * 173038651149017483694162575360000) * (173038651149017483694162575360000 : Int) = (-93025826834486709147052088256633 : Int) * 173038651149017483694162575360000 * 270372892420339818272129024 := rfl
  have hBridge57 : ((q11EdgeS002G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P04AtanValue.lo)) = N3.frac (-93025826834486709147052088256633) (173038651149017483694162575360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1100454851751 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1098568403801 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1098568403801) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (515594623345893453331 : Int) * (-1098568403801 : Int) * (692154604596069934776650301440000 : Int) = (-566415962377475980934052356511131 : Int) * 314755472843930845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.hi) - (1 : Rat))) = N3.frac (-566415962377475980934052356511131) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (799027639445 : Int) * (1081491569681359273088516096 : Int) = (303613525087514583377734375 : Int) * 62951094568786169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082P04AtanValue.hi) = N3.frac (303613525087514583377734375) (1081491569681359273088516096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-566415962377475980934052356511131 : Int) * 1081491569681359273088516096 + (303613525087514583377734375 : Int) * 692154604596069934776650301440000) * (692154604596069934776650301440000 : Int) = (-372103306321466647572302356511131 : Int) * 692154604596069934776650301440000 * 1081491569681359273088516096 := rfl
  have hBridge77 : ((q11EdgeS002G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P04AtanValue.hi)) = N3.frac (-372103306321466647572302356511131) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (173038651149017483694162575360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-591099026772 : Int) * 173038651149017483694162575360000 ≤ (-93025826834486709147052088256633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129071247919167481930543678881792 rfl
  have hInt80 : (-93025826834486709147052088256633 : Int) * 1099511627776 < ((-591099026772 : Int)+1) * 173038651149017483694162575360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43967403229850001763618896478207 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P04AtanValue.lo))) = N3.frac (-591099026772) 1099511627776 := root129_rdn_cert (-591099026772 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (692154604596069934776650301440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-591099025156 : Int)-1) * 692154604596069934776650301440000 < (-372103306321466647572302356511131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318385795958683047479875253305343 rfl
  have hInt84 : (-372103306321466647572302356511131 : Int) * 1099511627776 ≤ (-591099025156 : Int) * 692154604596069934776650301440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373768808637386887296775048134656 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P04AtanValue.hi))) = N3.frac (-591099025156) 1099511627776 := root129_rup_cert (-591099025156 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082P04.g.lo = N3.frac (-147774756693) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-591099026772 : Int) * 274877906944 = (-147774756693 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P04AtanValue.lo))) = q11EdgeS002G030082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082P04.g.hi = N3.frac (-147774756289) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-591099025156 : Int) * 274877906944 = (-147774756289 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P04AtanValue.hi))) = q11EdgeS002G030082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082P04.l.lo = N3.frac (275113712445) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (275113712445 : Int) * 549755813888 = (275113712445 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.lo) = q11EdgeS002G030082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082P04.l.hi = N3.frac (1100454851751) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1100454851751 : Int) * 2199023255552 = (1100454851751 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P04LogValue.hi) = q11EdgeS002G030082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082P04.a.lo = N3.frac (199756909861) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (199756909861 : Int) * 137438953472 = (199756909861 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G030082P04AtanValue.lo = q11EdgeS002G030082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082P04.a.hi = N3.frac (799027639445) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (799027639445 : Int) * 549755813888 = (799027639445 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G030082P04AtanValue.hi = q11EdgeS002G030082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082P04_exact : edge (q11EdgeS002G030082X - pinnedEdge 4) q11EdgeS002G030082Y = q11EdgeS002G030082P04 := by
  rw [q11EdgeS002G030082P04U_exact]
  exact q11EdgeS002G030082P04AtU_exact

end Li2Lean.P0.Q11Data
end
