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
def q11EdgeS004G027082P08U : Rat := ((4265095556982390356351 : Rat) / 6083348409525503245000)
def q11EdgeS004G027082P08LogArgument : Rat := ((46596977082154384458747403764563444766035201 : Rat) / 37007127871676469940066328070505530025000000)
def q11EdgeS004G027082P08AtanArgument : Rat := ((4265095556982390356351 : Rat) / 5329722035150000000000)
theorem q11EdgeS004G027082P08U_exact : q11EdgeS004G027082X - pinnedEdge 8 = q11EdgeS004G027082P08U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 32 - (40 : Int) * 6083348409525503245000) * (6083348409525503245000 : Int) = (4265095556982390356351 : Int) * 6083348409525503245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G027082X - pinnedEdge 8) = N3.frac (4265095556982390356351) (6083348409525503245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082P08U = N3.frac (4265095556982390356351) (6083348409525503245000) := rfl
  have hInt9 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4265095556982390356351 : Int) * 6083348409525503245000 = (4265095556982390356351 : Int) * 6083348409525503245000 := rfl
  have hBridge12 : (q11EdgeS004G027082X - pinnedEdge 8) = q11EdgeS004G027082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082P08LogArgument_exact : q11EdgeS004G027082P08U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082P08LogArgument := by
  have hBridge1 : q11EdgeS004G027082P08U = N3.frac (4265095556982390356351) (6083348409525503245000) := rfl
  have hInt2 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4265095556982390356351 : Int) * (4265095556982390356351 : Int) * (37007127871676469940066328070505530025000000 : Int) = (18191040110190926623224903764563444766035201 : Int) * 6083348409525503245000 * 6083348409525503245000 := rfl
  have hBridge6 : (q11EdgeS004G027082P08U * q11EdgeS004G027082P08U) = N3.frac (18191040110190926623224903764563444766035201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08U ^ 2) = (q11EdgeS004G027082P08U * q11EdgeS004G027082P08U) := pow_two q11EdgeS004G027082P08U
  have hBridge8 : (q11EdgeS004G027082P08U ^ 2) = N3.frac (18191040110190926623224903764563444766035201) (37007127871676469940066328070505530025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt10 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1065944407030000000 : Int) * (1065944407030000000 : Int) * (1480285114867058797602653122820221201 : Int) = (1136237478878538313420900000000000000 : Int) * 1216669681905100649 * 1216669681905100649 := rfl
  have hBridge14 : (q11EdgeS004G027082Y * q11EdgeS004G027082Y) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G027082Y ^ 2) = (q11EdgeS004G027082Y * q11EdgeS004G027082Y) := pow_two q11EdgeS004G027082Y
  have hBridge16 : (q11EdgeS004G027082Y ^ 2) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := hBridge15.trans hBridge14
  have hInt17 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((18191040110190926623224903764563444766035201 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 37007127871676469940066328070505530025000000) * (37007127871676469940066328070505530025000000 : Int) = (46596977082154384458747403764563444766035201 : Int) * 37007127871676469940066328070505530025000000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082P08U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (46596977082154384458747403764563444766035201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082P08LogArgument = N3.frac (46596977082154384458747403764563444766035201) (37007127871676469940066328070505530025000000) := rfl
  have hInt23 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46596977082154384458747403764563444766035201 : Int) * 37007127871676469940066328070505530025000000 = (46596977082154384458747403764563444766035201 : Int) * 37007127871676469940066328070505530025000000 := rfl
  have hBridge26 : ((q11EdgeS004G027082P08U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082P08AtanArgument_exact : q11EdgeS004G027082P08U / q11EdgeS004G027082Y = q11EdgeS004G027082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G027082P08U = N3.frac (4265095556982390356351) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4265095556982390356351 : Int) * 1216669681905100649 * (5329722035150000000000 : Int) = (4265095556982390356351 : Int) * 6083348409525503245000 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082P08U / q11EdgeS004G027082Y) = N3.frac (4265095556982390356351) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082P08AtanArgument = N3.frac (4265095556982390356351) (5329722035150000000000) := rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4265095556982390356351 : Int) * 5329722035150000000000 = (4265095556982390356351 : Int) * 5329722035150000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082P08U / q11EdgeS004G027082Y) = q11EdgeS004G027082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082P08LogK : Int := 0
def q11EdgeS004G027082P08LogDown : Rat := ((1384433785261 : Rat) / 1099511627776)
def q11EdgeS004G027082P08LogUp : Rat := ((692216892631 : Rat) / 549755813888)
def q11EdgeS004G027082P08LogY : Rat := ((284922157485 : Rat) / 2483945413037)
theorem q11EdgeS004G027082P08LogK_exact : logRed q11EdgeS004G027082P08LogArgument = q11EdgeS004G027082P08LogK := by
  have hBridge1 : q11EdgeS004G027082P08LogArgument = N3.frac (46596977082154384458747403764563444766035201) (37007127871676469940066328070505530025000000) := rfl
  have hInt2 : (37007127871676469940066328070505530025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3615528023627450399511981557467078584995199 : Int) * 46596977082154384458747403764563444766035201 + (4552438574564344208993320531047152492133154 : Int) * 37007127871676469940066328070505530025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082P08LogArgument.num = (46596977082154384458747403764563444766035201 : Int) ∧ q11EdgeS004G027082P08LogArgument.den = (37007127871676469940066328070505530025000000 : Nat) := N3.canonical hInt2 (-3615528023627450399511981557467078584995199) (4552438574564344208993320531047152492133154) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 46596977082154384458747403764563444766035201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (46596977082154384458747403764563444766035201 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 46596977082154384458747403764563444766035201 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37007127871676469940066328070505530025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37007127871676469940066328070505530025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37007127871676469940066328070505530025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (74014255743352939880132656141011060050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46596977082154384458747403764563444766035201 : Int) * 1 * (74014255743352939880132656141011060050000000 : Int) = (46596977082154384458747403764563444766035201 : Int) * 37007127871676469940066328070505530025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082P08LogArgument / pow2z (1 : Int)) = N3.frac (46596977082154384458747403764563444766035201) (74014255743352939880132656141011060050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (74014255743352939880132656141011060050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74014255743352939880132656141011060049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (46596977082154384458747403764563444766035201 : Int) * 3 ≤ (4 : Int) * 74014255743352939880132656141011060050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156266091726948606144288413270353905901894397 rfl
  have hBridge42 : (q11EdgeS004G027082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (74014255743352939880132656141011060050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74014255743352939880132656141011060049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (46596977082154384458747403764563444766035201 : Int) * 3 < (2 : Int) * 74014255743352939880132656141011060050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8237580240242726384023100988331785801894396 rfl
  have hBridge46 : (q11EdgeS004G027082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G027082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 46596977082154384458747403764563444766035201 : Int) - (Nat.log2 37007127871676469940066328070505530025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G027082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G027082P08LogDown_exact : rdn (q11EdgeS004G027082P08LogArgument / pow2z q11EdgeS004G027082P08LogK) = q11EdgeS004G027082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G027082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P08LogArgument = N3.frac (46596977082154384458747403764563444766035201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46596977082154384458747403764563444766035201 : Int) * 1 * (37007127871676469940066328070505530025000000 : Int) = (46596977082154384458747403764563444766035201 : Int) * 37007127871676469940066328070505530025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P08LogArgument / pow2z q11EdgeS004G027082P08LogK) = N3.frac (46596977082154384458747403764563444766035201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (37007127871676469940066328070505530025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1384433785261 : Int) * 37007127871676469940066328070505530025000000 ≤ (46596977082154384458747403764563444766035201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17624188100366259130033998385393367700342976 rfl
  have hInt18 : (46596977082154384458747403764563444766035201 : Int) * 1099511627776 < ((1384433785261 : Int)+1) * 37007127871676469940066328070505530025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19382939771310210810032329685112162324657023 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082P08LogArgument / pow2z q11EdgeS004G027082P08LogK)) = N3.frac (1384433785261) 1099511627776 := root129_rdn_cert (1384433785261 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P08LogDown = N3.frac (1384433785261) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1384433785261 : Int) * 1099511627776 = (1384433785261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082P08LogArgument / pow2z q11EdgeS004G027082P08LogK)) = q11EdgeS004G027082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P08LogUp_exact : rup (q11EdgeS004G027082P08LogArgument / pow2z q11EdgeS004G027082P08LogK) = q11EdgeS004G027082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G027082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P08LogArgument = N3.frac (46596977082154384458747403764563444766035201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46596977082154384458747403764563444766035201 : Int) * 1 * (37007127871676469940066328070505530025000000 : Int) = (46596977082154384458747403764563444766035201 : Int) * 37007127871676469940066328070505530025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P08LogArgument / pow2z q11EdgeS004G027082P08LogK) = N3.frac (46596977082154384458747403764563444766035201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (37007127871676469940066328070505530025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1384433785262 : Int)-1) * 37007127871676469940066328070505530025000000 < (46596977082154384458747403764563444766035201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17624188100366259130033998385393367700342975 rfl
  have hInt18 : (46596977082154384458747403764563444766035201 : Int) * 1099511627776 ≤ (1384433785262 : Int) * 37007127871676469940066328070505530025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19382939771310210810032329685112162324657024 rfl
  have hBridge19 : (rup (q11EdgeS004G027082P08LogArgument / pow2z q11EdgeS004G027082P08LogK)) = N3.frac (1384433785262) 1099511627776 := root129_rup_cert (1384433785262 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P08LogUp = N3.frac (692216892631) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1384433785262 : Int) * 549755813888 = (692216892631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082P08LogArgument / pow2z q11EdgeS004G027082P08LogK)) = q11EdgeS004G027082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P08LogY_exact : logCoordinate q11EdgeS004G027082P08LogDown = q11EdgeS004G027082P08LogY := by
  have hBridge1 : q11EdgeS004G027082P08LogDown = N3.frac (1384433785261) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1384433785261 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (284922157485 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082P08LogDown - (1 : Rat)) = N3.frac (284922157485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1384433785261 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2483945413037 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082P08LogDown + (1 : Rat)) = N3.frac (2483945413037) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (284922157485 : Int) * 1099511627776 * (2483945413037 : Int) = (284922157485 : Int) * 1099511627776 * (2483945413037 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082P08LogDown - (1 : Rat)) / (q11EdgeS004G027082P08LogDown + (1 : Rat))) = N3.frac (284922157485) (2483945413037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082P08LogDown = ((q11EdgeS004G027082P08LogDown - (1 : Rat)) / (q11EdgeS004G027082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082P08LogDown = N3.frac (284922157485) (2483945413037) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt23 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (284922157485 : Int) * 2483945413037 = (284922157485 : Int) * 2483945413037 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082P08LogDown = q11EdgeS004G027082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082P08LogH0 : Rat := ((98793604373019935309911067970987311193712088513016818277387978015721272247746886640443274926687748721890072384274369655584164 : Rat) / 98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339)
def q11EdgeS004G027082P08LogH1 : Rat := ((16068539337667094341339286445683060975321792796052438091361493859977057684772244674167324950499719371 : Rat) / 47824487049623745916840201388440669385696357178418822301013063039585077247962652319286794698431235393)
def q11EdgeS004G027082P08LogH2 : Rat := ((2608250378239331485102041711382399837905188236300763467917847008551285918624 : Rat) / 12918585832324633310558792453112066893626114422347125480821558103876889482495)
def q11EdgeS004G027082P08LogH3 : Rat := ((423087305670076674625843507535970436781475510946471 : Rat) / 2931290871484620570513618904538177688770809570522397)
def q11EdgeS004G027082P08LogH4 : Rat := ((68600458686856242098924084 : Rat) / 610828496679807700426773531)
def q11EdgeS004G027082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P08LogP1 : Rat := ((81180635825907141525225 : Rat) / 6169984814947552529563369)
def q11EdgeS004G027082P08LogP2 : Rat := ((6590295633098558082227874458118037539311300625 : Rat) / 38068712616683384032644401357638671282737786630161)
def q11EdgeS004G027082P08LogP3 : Rat := ((535004389775640190838244164019760065344456834301714549770040995765625 : Rat) / 234883378769538787464705317329310307156838444042675008742210147343216172409)
def q11EdgeS004G027082P08LogP4 : Rat := ((43431996531637924486816145599987524850816393660594973275653168007080539340425231829125390625 : Rat) / 1449226880291628664146672769346686951081707793285418857606456455745002340847353100584448324194885921)
def q11EdgeS004G027082P08LogP5 : Rat := ((3525837093626960406100348466469187153180991463734741352248113316028590414823692659818115924890541164054336416015625 : Rat) / 8941707844813163345443639752060469147807631747419330705171623215443629337183065836899296342025812765616239805263392895427849)
def q11EdgeS004G027082P08LogP6 : Rat := ((286229697079205134368134139252002861368431406534486312424312170696949366250018683347030059645066117977457732153336048315965299179931640625 : Rat) / 55170201622194624395658026830389588346477677660291704852051940226101649160334956786278529063371931144534668500508343817805569214719809249084412863281)
theorem q11EdgeS004G027082P08LogH6_exact : hsum (q11EdgeS004G027082P08LogY ^ 2) 6 0 = q11EdgeS004G027082P08LogH6 := by
  have hBridge1 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt2 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge6 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge8 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082P08LogH5_exact : hsum (q11EdgeS004G027082P08LogY ^ 2) 5 1 = q11EdgeS004G027082P08LogH5 := by
  have hBridge1 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt2 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge6 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge8 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81180635825907141525225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6169984814947552529563369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH6)) = q11EdgeS004G027082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P08LogY ^ 2) 5 0 q11EdgeS004G027082P08LogH6 q11EdgeS004G027082P08LogH5 q11EdgeS004G027082P08LogH6_exact hBridge32
theorem q11EdgeS004G027082P08LogH4_exact : hsum (q11EdgeS004G027082P08LogY ^ 2) 4 2 = q11EdgeS004G027082P08LogH4 := by
  have hBridge1 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt2 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge6 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge8 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P08LogH4 = N3.frac (68600458686856242098924084) (610828496679807700426773531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67869832964423077825197059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81180635825907141525225 : Int) * (1 : Int) * (67869832964423077825197059 : Int) = (81180635825907141525225 : Int) * 6169984814947552529563369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH5) = N3.frac (81180635825907141525225) (67869832964423077825197059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67869832964423077825197059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (610828496679807700426773531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67869832964423077825197059 + (81180635825907141525225 : Int) * 9) * (610828496679807700426773531 : Int) = (68600458686856242098924084 : Int) * 9 * 67869832964423077825197059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH5)) = N3.frac (68600458686856242098924084) (610828496679807700426773531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (610828496679807700426773531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (610828496679807700426773531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68600458686856242098924084 : Int) * 610828496679807700426773531 = (68600458686856242098924084 : Int) * 610828496679807700426773531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH5)) = q11EdgeS004G027082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P08LogY ^ 2) 4 1 q11EdgeS004G027082P08LogH5 q11EdgeS004G027082P08LogH4 q11EdgeS004G027082P08LogH5_exact hBridge32
theorem q11EdgeS004G027082P08LogH3_exact : hsum (q11EdgeS004G027082P08LogY ^ 2) 3 3 = q11EdgeS004G027082P08LogH3 := by
  have hBridge1 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt2 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge6 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge8 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P08LogH3 = N3.frac (423087305670076674625843507535970436781475510946471) (2931290871484620570513618904538177688770809570522397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P08LogH4 = N3.frac (68600458686856242098924084) (610828496679807700426773531) := rfl
  have hInt19 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (610828496679807700426773531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (418755838783517224359088414934025384110115652931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81180635825907141525225 : Int) * (68600458686856242098924084 : Int) * (418755838783517224359088414934025384110115652931771 : Int) = (618780983794207180965013228849293238765694002100 : Int) * 6169984814947552529563369 * 610828496679807700426773531 := rfl
  have hBridge23 : ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH4) = N3.frac (618780983794207180965013228849293238765694002100) (418755838783517224359088414934025384110115652931771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (418755838783517224359088414934025384110115652931771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2931290871484620570513618904538177688770809570522397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 418755838783517224359088414934025384110115652931771 + (618780983794207180965013228849293238765694002100 : Int) * 7) * (2931290871484620570513618904538177688770809570522397 : Int) = (423087305670076674625843507535970436781475510946471 : Int) * 7 * 418755838783517224359088414934025384110115652931771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH4)) = N3.frac (423087305670076674625843507535970436781475510946471) (2931290871484620570513618904538177688770809570522397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2931290871484620570513618904538177688770809570522397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2931290871484620570513618904538177688770809570522397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (423087305670076674625843507535970436781475510946471 : Int) * 2931290871484620570513618904538177688770809570522397 = (423087305670076674625843507535970436781475510946471 : Int) * 2931290871484620570513618904538177688770809570522397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH4)) = q11EdgeS004G027082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P08LogY ^ 2) 3 2 q11EdgeS004G027082P08LogH4 q11EdgeS004G027082P08LogH3 q11EdgeS004G027082P08LogH4_exact hBridge32
theorem q11EdgeS004G027082P08LogH2_exact : hsum (q11EdgeS004G027082P08LogY ^ 2) 2 4 = q11EdgeS004G027082P08LogH2 := by
  have hBridge1 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt2 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge6 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge8 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P08LogH2 = N3.frac (2608250378239331485102041711382399837905188236300763467917847008551285918624) (12918585832324633310558792453112066893626114422347125480821558103876889482495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P08LogH3 = N3.frac (423087305670076674625843507535970436781475510946471) (2931290871484620570513618904538177688770809570522397) := rfl
  have hInt19 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2931290871484620570513618904538177688770809570522397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2583717166464926662111758490622413378725222884469425096164311620775377896499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81180635825907141525225 : Int) * (423087305670076674625843507535970436781475510946471 : Int) * (2583717166464926662111758490622413378725222884469425096164311620775377896499 : Int) = (4906642354880964598056644151997291835993070366267674350707077555181604425 : Int) * 6169984814947552529563369 * 2931290871484620570513618904538177688770809570522397 := rfl
  have hBridge23 : ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH3) = N3.frac (4906642354880964598056644151997291835993070366267674350707077555181604425) (2583717166464926662111758490622413378725222884469425096164311620775377896499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2583717166464926662111758490622413378725222884469425096164311620775377896499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12918585832324633310558792453112066893626114422347125480821558103876889482495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2583717166464926662111758490622413378725222884469425096164311620775377896499 + (4906642354880964598056644151997291835993070366267674350707077555181604425 : Int) * 5) * (12918585832324633310558792453112066893626114422347125480821558103876889482495 : Int) = (2608250378239331485102041711382399837905188236300763467917847008551285918624 : Int) * 5 * 2583717166464926662111758490622413378725222884469425096164311620775377896499 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH3)) = N3.frac (2608250378239331485102041711382399837905188236300763467917847008551285918624) (12918585832324633310558792453112066893626114422347125480821558103876889482495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12918585832324633310558792453112066893626114422347125480821558103876889482495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12918585832324633310558792453112066893626114422347125480821558103876889482495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2608250378239331485102041711382399837905188236300763467917847008551285918624 : Int) * 12918585832324633310558792453112066893626114422347125480821558103876889482495 = (2608250378239331485102041711382399837905188236300763467917847008551285918624 : Int) * 12918585832324633310558792453112066893626114422347125480821558103876889482495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH3)) = q11EdgeS004G027082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P08LogY ^ 2) 2 3 q11EdgeS004G027082P08LogH3 q11EdgeS004G027082P08LogH2 q11EdgeS004G027082P08LogH3_exact hBridge32
theorem q11EdgeS004G027082P08LogH1_exact : hsum (q11EdgeS004G027082P08LogY ^ 2) 1 5 = q11EdgeS004G027082P08LogH1 := by
  have hBridge1 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt2 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge6 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge8 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P08LogH1 = N3.frac (16068539337667094341339286445683060975321792796052438091361493859977057684772244674167324950499719371) (47824487049623745916840201388440669385696357178418822301013063039585077247962652319286794698431235393) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P08LogH2 = N3.frac (2608250378239331485102041711382399837905188236300763467917847008551285918624) (12918585832324633310558792453112066893626114422347125480821558103876889482495) := rfl
  have hInt19 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12918585832324633310558792453112066893626114422347125480821558103876889482495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15941495683207915305613400462813556461898785726139607433671021013195025749320884106428931566143745131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81180635825907141525225 : Int) * (2608250378239331485102041711382399837905188236300763467917847008551285918624 : Int) * (15941495683207915305613400462813556461898785726139607433671021013195025749320884106428931566143745131 : Int) = (42347884819726345241961994289834837807669023304276885896824282260677311817120189246131128118658080 : Int) * 6169984814947552529563369 * 12918585832324633310558792453112066893626114422347125480821558103876889482495 := rfl
  have hBridge23 : ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH2) = N3.frac (42347884819726345241961994289834837807669023304276885896824282260677311817120189246131128118658080) (15941495683207915305613400462813556461898785726139607433671021013195025749320884106428931566143745131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15941495683207915305613400462813556461898785726139607433671021013195025749320884106428931566143745131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47824487049623745916840201388440669385696357178418822301013063039585077247962652319286794698431235393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15941495683207915305613400462813556461898785726139607433671021013195025749320884106428931566143745131 + (42347884819726345241961994289834837807669023304276885896824282260677311817120189246131128118658080 : Int) * 3) * (47824487049623745916840201388440669385696357178418822301013063039585077247962652319286794698431235393 : Int) = (16068539337667094341339286445683060975321792796052438091361493859977057684772244674167324950499719371 : Int) * 3 * 15941495683207915305613400462813556461898785726139607433671021013195025749320884106428931566143745131 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH2)) = N3.frac (16068539337667094341339286445683060975321792796052438091361493859977057684772244674167324950499719371) (47824487049623745916840201388440669385696357178418822301013063039585077247962652319286794698431235393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47824487049623745916840201388440669385696357178418822301013063039585077247962652319286794698431235393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47824487049623745916840201388440669385696357178418822301013063039585077247962652319286794698431235393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16068539337667094341339286445683060975321792796052438091361493859977057684772244674167324950499719371 : Int) * 47824487049623745916840201388440669385696357178418822301013063039585077247962652319286794698431235393 = (16068539337667094341339286445683060975321792796052438091361493859977057684772244674167324950499719371 : Int) * 47824487049623745916840201388440669385696357178418822301013063039585077247962652319286794698431235393 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH2)) = q11EdgeS004G027082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P08LogY ^ 2) 1 4 q11EdgeS004G027082P08LogH2 q11EdgeS004G027082P08LogH1 q11EdgeS004G027082P08LogH2_exact hBridge32
theorem q11EdgeS004G027082P08LogH0_exact : hsum (q11EdgeS004G027082P08LogY ^ 2) 0 6 = q11EdgeS004G027082P08LogH0 := by
  have hBridge1 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt2 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge6 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge8 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P08LogH0 = N3.frac (98793604373019935309911067970987311193712088513016818277387978015721272247746886640443274926687748721890072384274369655584164) (98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P08LogH1 = N3.frac (16068539337667094341339286445683060975321792796052438091361493859977057684772244674167324950499719371) (47824487049623745916840201388440669385696357178418822301013063039585077247962652319286794698431235393) := rfl
  have hInt19 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47824487049623745916840201388440669385696357178418822301013063039585077247962652319286794698431235393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81180635825907141525225 : Int) * (16068539337667094341339286445683060975321792796052438091361493859977057684772244674167324950499719371 : Int) * (98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 : Int) = (434818080075138510031030698322150567828139291404180520500122645841349538733162434551015164403808300111434526377047805877825 : Int) * 6169984814947552529563369 * 47824487049623745916840201388440669385696357178418822301013063039585077247962652319286794698431235393 := rfl
  have hBridge23 : ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH1) = N3.frac (434818080075138510031030698322150567828139291404180520500122645841349538733162434551015164403808300111434526377047805877825) (98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 + (434818080075138510031030698322150567828139291404180520500122645841349538733162434551015164403808300111434526377047805877825 : Int) * 1) * (98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 : Int) = (98793604373019935309911067970987311193712088513016818277387978015721272247746886640443274926687748721890072384274369655584164 : Int) * 1 * 98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH1)) = N3.frac (98793604373019935309911067970987311193712088513016818277387978015721272247746886640443274926687748721890072384274369655584164) (98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98793604373019935309911067970987311193712088513016818277387978015721272247746886640443274926687748721890072384274369655584164 : Int) * 98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 = (98793604373019935309911067970987311193712088513016818277387978015721272247746886640443274926687748721890072384274369655584164 : Int) * 98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P08LogY ^ 2) * q11EdgeS004G027082P08LogH1)) = q11EdgeS004G027082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P08LogY ^ 2) 0 5 q11EdgeS004G027082P08LogH1 q11EdgeS004G027082P08LogH0 q11EdgeS004G027082P08LogH1_exact hBridge32
theorem q11EdgeS004G027082P08LogP0_exact : (q11EdgeS004G027082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P08LogP0 := by
  have hBridge1 : q11EdgeS004G027082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082P08LogP1_exact : (q11EdgeS004G027082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P08LogP1 := by
  have hBridge1 : q11EdgeS004G027082P08LogP1 = N3.frac (81180635825907141525225) (6169984814947552529563369) := rfl
  have hBridge2 : q11EdgeS004G027082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt4 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge8 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge10 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (81180635825907141525225 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 1 * 6169984814947552529563369 := rfl
  have hBridge15 : (q11EdgeS004G027082P08LogP0 * (q11EdgeS004G027082P08LogY ^ 2)) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81180635825907141525225 : Int) * 6169984814947552529563369 = (81180635825907141525225 : Int) * 6169984814947552529563369 := rfl
  have hBridge19 : (q11EdgeS004G027082P08LogP0 * (q11EdgeS004G027082P08LogY ^ 2)) = q11EdgeS004G027082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P08LogY ^ 2) 0 q11EdgeS004G027082P08LogP0 q11EdgeS004G027082P08LogP1 q11EdgeS004G027082P08LogP0_exact hBridge19
theorem q11EdgeS004G027082P08LogP2_exact : (q11EdgeS004G027082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P08LogP2 := by
  have hBridge1 : q11EdgeS004G027082P08LogP2 = N3.frac (6590295633098558082227874458118037539311300625) (38068712616683384032644401357638671282737786630161) := rfl
  have hBridge2 : q11EdgeS004G027082P08LogP1 = N3.frac (81180635825907141525225) (6169984814947552529563369) := rfl
  have hBridge3 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt4 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge8 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge10 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge9.trans hBridge8
  have hInt11 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38068712616683384032644401357638671282737786630161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81180635825907141525225 : Int) * (81180635825907141525225 : Int) * (38068712616683384032644401357638671282737786630161 : Int) = (6590295633098558082227874458118037539311300625 : Int) * 6169984814947552529563369 * 6169984814947552529563369 := rfl
  have hBridge15 : (q11EdgeS004G027082P08LogP1 * (q11EdgeS004G027082P08LogY ^ 2)) = N3.frac (6590295633098558082227874458118037539311300625) (38068712616683384032644401357638671282737786630161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38068712616683384032644401357638671282737786630161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38068712616683384032644401357638671282737786630161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6590295633098558082227874458118037539311300625 : Int) * 38068712616683384032644401357638671282737786630161 = (6590295633098558082227874458118037539311300625 : Int) * 38068712616683384032644401357638671282737786630161 := rfl
  have hBridge19 : (q11EdgeS004G027082P08LogP1 * (q11EdgeS004G027082P08LogY ^ 2)) = q11EdgeS004G027082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P08LogY ^ 2) 1 q11EdgeS004G027082P08LogP1 q11EdgeS004G027082P08LogP2 q11EdgeS004G027082P08LogP1_exact hBridge19
theorem q11EdgeS004G027082P08LogP3_exact : (q11EdgeS004G027082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P08LogP3 := by
  have hBridge1 : q11EdgeS004G027082P08LogP3 = N3.frac (535004389775640190838244164019760065344456834301714549770040995765625) (234883378769538787464705317329310307156838444042675008742210147343216172409) := rfl
  have hBridge2 : q11EdgeS004G027082P08LogP2 = N3.frac (6590295633098558082227874458118037539311300625) (38068712616683384032644401357638671282737786630161) := rfl
  have hBridge3 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt4 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge8 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge10 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge9.trans hBridge8
  have hInt11 : (38068712616683384032644401357638671282737786630161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (234883378769538787464705317329310307156838444042675008742210147343216172409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6590295633098558082227874458118037539311300625 : Int) * (81180635825907141525225 : Int) * (234883378769538787464705317329310307156838444042675008742210147343216172409 : Int) = (535004389775640190838244164019760065344456834301714549770040995765625 : Int) * 38068712616683384032644401357638671282737786630161 * 6169984814947552529563369 := rfl
  have hBridge15 : (q11EdgeS004G027082P08LogP2 * (q11EdgeS004G027082P08LogY ^ 2)) = N3.frac (535004389775640190838244164019760065344456834301714549770040995765625) (234883378769538787464705317329310307156838444042675008742210147343216172409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (234883378769538787464705317329310307156838444042675008742210147343216172409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (234883378769538787464705317329310307156838444042675008742210147343216172409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (535004389775640190838244164019760065344456834301714549770040995765625 : Int) * 234883378769538787464705317329310307156838444042675008742210147343216172409 = (535004389775640190838244164019760065344456834301714549770040995765625 : Int) * 234883378769538787464705317329310307156838444042675008742210147343216172409 := rfl
  have hBridge19 : (q11EdgeS004G027082P08LogP2 * (q11EdgeS004G027082P08LogY ^ 2)) = q11EdgeS004G027082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P08LogY ^ 2) 2 q11EdgeS004G027082P08LogP2 q11EdgeS004G027082P08LogP3 q11EdgeS004G027082P08LogP2_exact hBridge19
theorem q11EdgeS004G027082P08LogP4_exact : (q11EdgeS004G027082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P08LogP4 := by
  have hBridge1 : q11EdgeS004G027082P08LogP4 = N3.frac (43431996531637924486816145599987524850816393660594973275653168007080539340425231829125390625) (1449226880291628664146672769346686951081707793285418857606456455745002340847353100584448324194885921) := rfl
  have hBridge2 : q11EdgeS004G027082P08LogP3 = N3.frac (535004389775640190838244164019760065344456834301714549770040995765625) (234883378769538787464705317329310307156838444042675008742210147343216172409) := rfl
  have hBridge3 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt4 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge8 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge10 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge9.trans hBridge8
  have hInt11 : (234883378769538787464705317329310307156838444042675008742210147343216172409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1449226880291628664146672769346686951081707793285418857606456455745002340847353100584448324194885921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (535004389775640190838244164019760065344456834301714549770040995765625 : Int) * (81180635825907141525225 : Int) * (1449226880291628664146672769346686951081707793285418857606456455745002340847353100584448324194885921 : Int) = (43431996531637924486816145599987524850816393660594973275653168007080539340425231829125390625 : Int) * 234883378769538787464705317329310307156838444042675008742210147343216172409 * 6169984814947552529563369 := rfl
  have hBridge15 : (q11EdgeS004G027082P08LogP3 * (q11EdgeS004G027082P08LogY ^ 2)) = N3.frac (43431996531637924486816145599987524850816393660594973275653168007080539340425231829125390625) (1449226880291628664146672769346686951081707793285418857606456455745002340847353100584448324194885921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1449226880291628664146672769346686951081707793285418857606456455745002340847353100584448324194885921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1449226880291628664146672769346686951081707793285418857606456455745002340847353100584448324194885921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43431996531637924486816145599987524850816393660594973275653168007080539340425231829125390625 : Int) * 1449226880291628664146672769346686951081707793285418857606456455745002340847353100584448324194885921 = (43431996531637924486816145599987524850816393660594973275653168007080539340425231829125390625 : Int) * 1449226880291628664146672769346686951081707793285418857606456455745002340847353100584448324194885921 := rfl
  have hBridge19 : (q11EdgeS004G027082P08LogP3 * (q11EdgeS004G027082P08LogY ^ 2)) = q11EdgeS004G027082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P08LogY ^ 2) 3 q11EdgeS004G027082P08LogP3 q11EdgeS004G027082P08LogP4 q11EdgeS004G027082P08LogP3_exact hBridge19
theorem q11EdgeS004G027082P08LogP5_exact : (q11EdgeS004G027082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P08LogP5 := by
  have hBridge1 : q11EdgeS004G027082P08LogP5 = N3.frac (3525837093626960406100348466469187153180991463734741352248113316028590414823692659818115924890541164054336416015625) (8941707844813163345443639752060469147807631747419330705171623215443629337183065836899296342025812765616239805263392895427849) := rfl
  have hBridge2 : q11EdgeS004G027082P08LogP4 = N3.frac (43431996531637924486816145599987524850816393660594973275653168007080539340425231829125390625) (1449226880291628664146672769346686951081707793285418857606456455745002340847353100584448324194885921) := rfl
  have hBridge3 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt4 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge8 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge10 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge9.trans hBridge8
  have hInt11 : (1449226880291628664146672769346686951081707793285418857606456455745002340847353100584448324194885921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8941707844813163345443639752060469147807631747419330705171623215443629337183065836899296342025812765616239805263392895427849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43431996531637924486816145599987524850816393660594973275653168007080539340425231829125390625 : Int) * (81180635825907141525225 : Int) * (8941707844813163345443639752060469147807631747419330705171623215443629337183065836899296342025812765616239805263392895427849 : Int) = (3525837093626960406100348466469187153180991463734741352248113316028590414823692659818115924890541164054336416015625 : Int) * 1449226880291628664146672769346686951081707793285418857606456455745002340847353100584448324194885921 * 6169984814947552529563369 := rfl
  have hBridge15 : (q11EdgeS004G027082P08LogP4 * (q11EdgeS004G027082P08LogY ^ 2)) = N3.frac (3525837093626960406100348466469187153180991463734741352248113316028590414823692659818115924890541164054336416015625) (8941707844813163345443639752060469147807631747419330705171623215443629337183065836899296342025812765616239805263392895427849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8941707844813163345443639752060469147807631747419330705171623215443629337183065836899296342025812765616239805263392895427849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8941707844813163345443639752060469147807631747419330705171623215443629337183065836899296342025812765616239805263392895427849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3525837093626960406100348466469187153180991463734741352248113316028590414823692659818115924890541164054336416015625 : Int) * 8941707844813163345443639752060469147807631747419330705171623215443629337183065836899296342025812765616239805263392895427849 = (3525837093626960406100348466469187153180991463734741352248113316028590414823692659818115924890541164054336416015625 : Int) * 8941707844813163345443639752060469147807631747419330705171623215443629337183065836899296342025812765616239805263392895427849 := rfl
  have hBridge19 : (q11EdgeS004G027082P08LogP4 * (q11EdgeS004G027082P08LogY ^ 2)) = q11EdgeS004G027082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P08LogY ^ 2) 4 q11EdgeS004G027082P08LogP4 q11EdgeS004G027082P08LogP5 q11EdgeS004G027082P08LogP4_exact hBridge19
theorem q11EdgeS004G027082P08LogP6_exact : (q11EdgeS004G027082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P08LogP6 := by
  have hBridge1 : q11EdgeS004G027082P08LogP6 = N3.frac (286229697079205134368134139252002861368431406534486312424312170696949366250018683347030059645066117977457732153336048315965299179931640625) (55170201622194624395658026830389588346477677660291704852051940226101649160334956786278529063371931144534668500508343817805569214719809249084412863281) := rfl
  have hBridge2 : q11EdgeS004G027082P08LogP5 = N3.frac (3525837093626960406100348466469187153180991463734741352248113316028590414823692659818115924890541164054336416015625) (8941707844813163345443639752060469147807631747419330705171623215443629337183065836899296342025812765616239805263392895427849) := rfl
  have hBridge3 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hInt4 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge8 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge10 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge9.trans hBridge8
  have hInt11 : (8941707844813163345443639752060469147807631747419330705171623215443629337183065836899296342025812765616239805263392895427849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55170201622194624395658026830389588346477677660291704852051940226101649160334956786278529063371931144534668500508343817805569214719809249084412863281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3525837093626960406100348466469187153180991463734741352248113316028590414823692659818115924890541164054336416015625 : Int) * (81180635825907141525225 : Int) * (55170201622194624395658026830389588346477677660291704852051940226101649160334956786278529063371931144534668500508343817805569214719809249084412863281 : Int) = (286229697079205134368134139252002861368431406534486312424312170696949366250018683347030059645066117977457732153336048315965299179931640625 : Int) * 8941707844813163345443639752060469147807631747419330705171623215443629337183065836899296342025812765616239805263392895427849 * 6169984814947552529563369 := rfl
  have hBridge15 : (q11EdgeS004G027082P08LogP5 * (q11EdgeS004G027082P08LogY ^ 2)) = N3.frac (286229697079205134368134139252002861368431406534486312424312170696949366250018683347030059645066117977457732153336048315965299179931640625) (55170201622194624395658026830389588346477677660291704852051940226101649160334956786278529063371931144534668500508343817805569214719809249084412863281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55170201622194624395658026830389588346477677660291704852051940226101649160334956786278529063371931144534668500508343817805569214719809249084412863281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55170201622194624395658026830389588346477677660291704852051940226101649160334956786278529063371931144534668500508343817805569214719809249084412863281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (286229697079205134368134139252002861368431406534486312424312170696949366250018683347030059645066117977457732153336048315965299179931640625 : Int) * 55170201622194624395658026830389588346477677660291704852051940226101649160334956786278529063371931144534668500508343817805569214719809249084412863281 = (286229697079205134368134139252002861368431406534486312424312170696949366250018683347030059645066117977457732153336048315965299179931640625 : Int) * 55170201622194624395658026830389588346477677660291704852051940226101649160334956786278529063371931144534668500508343817805569214719809249084412863281 := rfl
  have hBridge19 : (q11EdgeS004G027082P08LogP5 * (q11EdgeS004G027082P08LogY ^ 2)) = q11EdgeS004G027082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P08LogY ^ 2) 5 q11EdgeS004G027082P08LogP5 q11EdgeS004G027082P08LogP6 q11EdgeS004G027082P08LogP5_exact hBridge19
def q11EdgeS004G027082P08LogPositive : QI := ⟨((253355110067 : Rat) / 1099511627776), ((253355110071 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082P08LogPositive_exact : logPos q11EdgeS004G027082P08LogArgument q11EdgeS004G027082P08LogK = q11EdgeS004G027082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082P08LogArgument q11EdgeS004G027082P08LogK q11EdgeS004G027082P08LogDown q11EdgeS004G027082P08LogUp q11EdgeS004G027082P08LogY q11EdgeS004G027082P08LogH0 q11EdgeS004G027082P08LogP6 q11EdgeS004G027082P08LogPositive
    q11EdgeS004G027082P08LogDown_exact q11EdgeS004G027082P08LogUp_exact q11EdgeS004G027082P08LogY_exact q11EdgeS004G027082P08LogH0_exact q11EdgeS004G027082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P08LogDown = N3.frac (1384433785261) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082P08LogUp = N3.frac (692216892631) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G027082P08LogY = N3.frac (284922157485) (2483945413037) := rfl
  have hBridge7 : q11EdgeS004G027082P08LogH0 = N3.frac (98793604373019935309911067970987311193712088513016818277387978015721272247746886640443274926687748721890072384274369655584164) (98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339) := rfl
  have hBridge8 : q11EdgeS004G027082P08LogP6 = N3.frac (286229697079205134368134139252002861368431406534486312424312170696949366250018683347030059645066117977457732153336048315965299179931640625) (55170201622194624395658026830389588346477677660291704852051940226101649160334956786278529063371931144534668500508343817805569214719809249084412863281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1384433785261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1384433785260 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2483945413037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2483945413036 rfl
  have hInt15 : (0 : Int) * 2483945413037 ≤ (284922157485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284922157485 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G027082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (284922157485 : Int) * (98793604373019935309911067970987311193712088513016818277387978015721272247746886640443274926687748721890072384274369655584164 : Int) * (244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543 : Int) = (28148486903680370693414993589774186090871539025054037369683563886641054137237098371786821348870878570758470670730271388457456384880067540 : Int) * 2483945413037 * 98358786292944796799880037272665160625883949221612637756887855369879922709013724205892259762283940421778637857897321849706339 := rfl
  have hBridge21 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogH0) = N3.frac (28148486903680370693414993589774186090871539025054037369683563886641054137237098371786821348870878570758470670730271388457456384880067540) (244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (28148486903680370693414993589774186090871539025054037369683563886641054137237098371786821348870878570758470670730271388457456384880067540 : Int) * (244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543 : Int) = (56296973807360741386829987179548372181743078050108074739367127773282108274474196743573642697741757141516941341460542776914912769760135080 : Int) * 1 * 244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogH0)) = N3.frac (56296973807360741386829987179548372181743078050108074739367127773282108274474196743573642697741757141516941341460542776914912769760135080) (244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (55170201622194624395658026830389588346477677660291704852051940226101649160334956786278529063371931144534668500508343817805569214719809249084412863281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (137039769255776793720873853964616493968915896899993826582635053641901296091915078471762167008442200254763491293661071528983860098016088325442834723761159355994397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (284922157485 : Int) * (286229697079205134368134139252002861368431406534486312424312170696949366250018683347030059645066117977457732153336048315965299179931640625 : Int) * (137039769255776793720873853964616493968915896899993826582635053641901296091915078471762167008442200254763491293661071528983860098016088325442834723761159355994397 : Int) = (81553182828085129813058101189564079368486835820038967192136784442118409539758767180794845561220471669610801640523761726409034012739624261690673828125 : Int) * 2483945413037 * 55170201622194624395658026830389588346477677660291704852051940226101649160334956786278529063371931144534668500508343817805569214719809249084412863281 := rfl
  have hBridge31 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogP6) = N3.frac (81553182828085129813058101189564079368486835820038967192136784442118409539758767180794845561220471669610801640523761726409034012739624261690673828125) (137039769255776793720873853964616493968915896899993826582635053641901296091915078471762167008442200254763491293661071528983860098016088325442834723761159355994397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2483945413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (284922157485 : Int) * (284922157485 : Int) * (6169984814947552529563369 : Int) = (81180635825907141525225 : Int) * 2483945413037 * 2483945413037 := rfl
  have hBridge36 : (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) = N3.frac (81180635825907141525225) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G027082P08LogY ^ 2) = (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogY) := pow_two q11EdgeS004G027082P08LogY
  have hBridge38 : (q11EdgeS004G027082P08LogY ^ 2) = N3.frac (81180635825907141525225) (6169984814947552529563369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6169984814947552529563369 - (81180635825907141525225 : Int) * 1) * (6169984814947552529563369 : Int) = (6088804179121645388038144 : Int) * 1 * 6169984814947552529563369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G027082P08LogY ^ 2)) = N3.frac (6088804179121645388038144) (6169984814947552529563369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (137039769255776793720873853964616493968915896899993826582635053641901296091915078471762167008442200254763491293661071528983860098016088325442834723761159355994397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6169984814947552529563369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (135236689356022757030659275553265523580448058234647056109738934292864467779766363432463643880338652472718157836491778973343330350506285336476963291372536801001472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6088804179121645388038144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (81553182828085129813058101189564079368486835820038967192136784442118409539758767180794845561220471669610801640523761726409034012739624261690673828125 : Int) * 6169984814947552529563369 * (135236689356022757030659275553265523580448058234647056109738934292864467779766363432463643880338652472718157836491778973343330350506285336476963291372536801001472 : Int) = (81553182828085129813058101189564079368486835820038967192136784442118409539758767180794845561220471669610801640523761726409034012739624261690673828125 : Int) * 137039769255776793720873853964616493968915896899993826582635053641901296091915078471762167008442200254763491293661071528983860098016088325442834723761159355994397 * (6088804179121645388038144 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogP6) / ((1 : Rat) - (q11EdgeS004G027082P08LogY ^ 2))) = N3.frac (81553182828085129813058101189564079368486835820038967192136784442118409539758767180794845561220471669610801640523761726409034012739624261690673828125) (135236689356022757030659275553265523580448058234647056109738934292864467779766363432463643880338652472718157836491778973343330350506285336476963291372536801001472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (135236689356022757030659275553265523580448058234647056109738934292864467779766363432463643880338652472718157836491778973343330350506285336476963291372536801001472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (67618344678011378515329637776632761790224029117323528054869467146432233889883181716231821940169326236359078918245889486671665175253142668238481645686268400500736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (81553182828085129813058101189564079368486835820038967192136784442118409539758767180794845561220471669610801640523761726409034012739624261690673828125 : Int) * (67618344678011378515329637776632761790224029117323528054869467146432233889883181716231821940169326236359078918245889486671665175253142668238481645686268400500736 : Int) = (81553182828085129813058101189564079368486835820038967192136784442118409539758767180794845561220471669610801640523761726409034012739624261690673828125 : Int) * 1 * 135236689356022757030659275553265523580448058234647056109738934292864467779766363432463643880338652472718157836491778973343330350506285336476963291372536801001472 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogP6) / ((1 : Rat) - (q11EdgeS004G027082P08LogY ^ 2)))) = N3.frac (81553182828085129813058101189564079368486835820038967192136784442118409539758767180794845561220471669610801640523761726409034012739624261690673828125) (67618344678011378515329637776632761790224029117323528054869467146432233889883181716231821940169326236359078918245889486671665175253142668238481645686268400500736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G027082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G027082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G027082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G027082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((692216892631 : Int) * 1099511627776 - (1384433785261 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G027082P08LogUp - q11EdgeS004G027082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1384433785261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1384433785261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1384433785261 : Int) = (1 : Int) * 1099511627776 * (1384433785261 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G027082P08LogUp - q11EdgeS004G027082P08LogDown) / q11EdgeS004G027082P08LogDown) = N3.frac (1) (1384433785261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (67618344678011378515329637776632761790224029117323528054869467146432233889883181716231821940169326236359078918245889486671665175253142668238481645686268400500736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((56296973807360741386829987179548372181743078050108074739367127773282108274474196743573642697741757141516941341460542776914912769760135080 : Int) * 67618344678011378515329637776632761790224029117323528054869467146432233889883181716231821940169326236359078918245889486671665175253142668238481645686268400500736 - (81553182828085129813058101189564079368486835820038967192136784442118409539758767180794845561220471669610801640523761726409034012739624261690673828125 : Int) * 244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543) * (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) = (171390624694182860159310217528169916823312310909753871420441067142853345842553630483177595535583627088425816130397821005028746632636029752487248158835773404136385 : Int) * 244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543 * 67618344678011378515329637776632761790224029117323528054869467146432233889883181716231821940169326236359078918245889486671665175253142668238481645686268400500736 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogP6) / ((1 : Rat) - (q11EdgeS004G027082P08LogY ^ 2))))) = N3.frac (171390624694182860159310217528169916823312310909753871420441067142853345842553630483177595535583627088425816130397821005028746632636029752487248158835773404136385) (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G027082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((171390624694182860159310217528169916823312310909753871420441067142853345842553630483177595535583627088425816130397821005028746632636029752487248158835773404136385 : Int) * 1 + (0 : Int) * 743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096) * (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) = (171390624694182860159310217528169916823312310909753871420441067142853345842553630483177595535583627088425816130397821005028746632636029752487248158835773404136385 : Int) * 743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogP6) / ((1 : Rat) - (q11EdgeS004G027082P08LogY ^ 2))))) + ((q11EdgeS004G027082P08LogK : Rat) * L2.lo)) = N3.frac (171390624694182860159310217528169916823312310909753871420441067142853345842553630483177595535583627088425816130397821005028746632636029752487248158835773404136385) (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (67618344678011378515329637776632761790224029117323528054869467146432233889883181716231821940169326236359078918245889486671665175253142668238481645686268400500736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((56296973807360741386829987179548372181743078050108074739367127773282108274474196743573642697741757141516941341460542776914912769760135080 : Int) * 67618344678011378515329637776632761790224029117323528054869467146432233889883181716231821940169326236359078918245889486671665175253142668238481645686268400500736 + (81553182828085129813058101189564079368486835820038967192136784442118409539758767180794845561220471669610801640523761726409034012739624261690673828125 : Int) * 244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543) * (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) = (171390624695977030181528090384057195049482720655860581808481924421080355100280235493052288413561113690772666507129258641120269390617028500767519892592968228355135 : Int) * 244317856044246777366118055015301217400661255682507338140251865098425503022534731135506654004347677825446838604118008034304937064512141543 * 67618344678011378515329637776632761790224029117323528054869467146432233889883181716231821940169326236359078918245889486671665175253142668238481645686268400500736 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogP6) / ((1 : Rat) - (q11EdgeS004G027082P08LogY ^ 2))))) = N3.frac (171390624695977030181528090384057195049482720655860581808481924421080355100280235493052288413561113690772666507129258641120269390617028500767519892592968228355135) (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1384433785261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((171390624695977030181528090384057195049482720655860581808481924421080355100280235493052288413561113690772666507129258641120269390617028500767519892592968228355135 : Int) * 1384433785261 + (1 : Int) * 743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096) * (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) = (171390624696514290828715994812980520522642834580122892834110423967495661453842215067618245954041704550722265594783063988136603283958215035568629852335487512951871 : Int) * 743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 * 1384433785261 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogP6) / ((1 : Rat) - (q11EdgeS004G027082P08LogY ^ 2))))) + ((q11EdgeS004G027082P08LogUp - q11EdgeS004G027082P08LogDown) / q11EdgeS004G027082P08LogDown)) = N3.frac (171390624696514290828715994812980520522642834580122892834110423967495661453842215067618245954041704550722265594783063988136603283958215035568629852335487512951871) (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G027082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((171390624696514290828715994812980520522642834580122892834110423967495661453842215067618245954041704550722265594783063988136603283958215035568629852335487512951871 : Int) * 1 + (0 : Int) * 743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096) * (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Int) = (171390624696514290828715994812980520522642834580122892834110423967495661453842215067618245954041704550722265594783063988136603283958215035568629852335487512951871 : Int) * 743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogP6) / ((1 : Rat) - (q11EdgeS004G027082P08LogY ^ 2))))) + ((q11EdgeS004G027082P08LogUp - q11EdgeS004G027082P08LogDown) / q11EdgeS004G027082P08LogDown)) + ((q11EdgeS004G027082P08LogK : Rat) * L2.hi)) = N3.frac (171390624696514290828715994812980520522642834580122892834110423967495661453842215067618245954041704550722265594783063988136603283958215035568629852335487512951871) (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (253355110067 : Int) * 743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 ≤ (171390624694182860159310217528169916823312310909753871420441067142853345842553630483177595535583627088425816130397821005028746632636029752487248158835773404136385 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141417509235422273200372616710236474718814226314584107895422553785572784768184162688307840639398319618792767556445032091980900611860201978538122688837283718627328 rfl
  have hInt114 : (171390624694182860159310217528169916823312310909753871420441067142853345842553630483177595535583627088425816130397821005028746632636029752487248158835773404136385 : Int) * 1099511627776 < ((253355110067 : Int)+1) * 743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602384282222702890468253398832723904973650093975974700708141584825181788020530836190242200702464268981157100544259752261407416315924367372085175413711668686880767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogP6) / ((1 : Rat) - (q11EdgeS004G027082P08LogY ^ 2))))) + ((q11EdgeS004G027082P08LogK : Rat) * L2.lo))) = N3.frac (253355110067) 1099511627776 := root129_rdn_cert (253355110067 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((253355110071 : Int)-1) * 743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 < (171390624696514290828715994812980520522642834580122892834110423967495661453842215067618245954041704550722265594783063988136603283958215035568629852335487512951871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473447265226282287275127003397506697891362058590702861398177164691157183727439230115674023198878971470485014764532217101540353050787832825706406355538629598642175 rfl
  have hInt118 : (171390624696514290828715994812980520522642834580122892834110423967495661453842215067618245954041704550722265594783063988136603283958215035568629852335487512951871 : Int) * 1099511627776 ≤ (253355110071 : Int) * 743801791458125163668626015542960379692464320290558808603564138610754572788714998878550041341862588599949868100704784353388316927784569350623298102548952405508096 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270354526231842876393499012145453681801102261699855947205386973919597389061275768762876018142983617129464853336172567251847963876996736524916891747010322806865920 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogP6) / ((1 : Rat) - (q11EdgeS004G027082P08LogY ^ 2))))) + ((q11EdgeS004G027082P08LogUp - q11EdgeS004G027082P08LogDown) / q11EdgeS004G027082P08LogDown)) + ((q11EdgeS004G027082P08LogK : Rat) * L2.hi))) = N3.frac (253355110071) 1099511627776 := root129_rup_cert (253355110071 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G027082P08LogPositive.lo = N3.frac (253355110067) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G027082P08LogPositive.hi = N3.frac (253355110071) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (253355110067 : Int) * 1099511627776 = (253355110067 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogP6) / ((1 : Rat) - (q11EdgeS004G027082P08LogY ^ 2))))) + ((q11EdgeS004G027082P08LogK : Rat) * L2.lo))) = q11EdgeS004G027082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (253355110071 : Int) * 1099511627776 = (253355110071 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082P08LogY * q11EdgeS004G027082P08LogP6) / ((1 : Rat) - (q11EdgeS004G027082P08LogY ^ 2))))) + ((q11EdgeS004G027082P08LogUp - q11EdgeS004G027082P08LogDown) / q11EdgeS004G027082P08LogDown)) + ((q11EdgeS004G027082P08LogK : Rat) * L2.hi))) = q11EdgeS004G027082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G027082P08LogValue : QI := ⟨((253355110067 : Rat) / 1099511627776), ((253355110071 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082P08LogValue_exact : logI q11EdgeS004G027082P08LogArgument = q11EdgeS004G027082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082P08LogArgument q11EdgeS004G027082P08LogK q11EdgeS004G027082P08LogPositive q11EdgeS004G027082P08LogValue q11EdgeS004G027082P08LogK_exact q11EdgeS004G027082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P08LogArgument = N3.frac (46596977082154384458747403764563444766035201) (37007127871676469940066328070505530025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt7 : (0 : Int) * 37007127871676469940066328070505530025000000 < (46596977082154384458747403764563444766035201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46596977082154384458747403764563444766035200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P08LogPositive.lo = N3.frac (253355110067) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G027082P08LogPositive.hi = N3.frac (253355110071) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G027082P08LogValue.lo = N3.frac (253355110067) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G027082P08LogValue.hi = N3.frac (253355110071) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (253355110067 : Int) * 1099511627776 = (253355110067 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G027082P08LogPositive.lo = q11EdgeS004G027082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (253355110071 : Int) * 1099511627776 = (253355110071 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G027082P08LogPositive.hi = q11EdgeS004G027082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082P08AtanMagnitude : Rat := ((4265095556982390356351 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082P08AtanReduced : Rat := ((4265095556982390356351 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082P08AtanRatio : Rat := ((1071216122479561425404 : Rat) / 34114174811547171069053)
def q11EdgeS004G027082P08AtanDown : Rat := ((34525665329 : Rat) / 1099511627776)
def q11EdgeS004G027082P08AtanUp : Rat := ((17262832665 : Rat) / 549755813888)
def q11EdgeS004G027082P08AtanIndex : Nat := 3
theorem q11EdgeS004G027082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082P08AtanArgument = q11EdgeS004G027082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082P08AtanArgument = N3.frac (4265095556982390356351) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (0 : Int) * 5329722035150000000000 ≤ (4265095556982390356351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4265095556982390356351 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082P08AtanMagnitude = N3.frac (4265095556982390356351) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4265095556982390356351 : Int) * 5329722035150000000000 = (4265095556982390356351 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082P08AtanArgument = q11EdgeS004G027082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082P08AtanMagnitude = q11EdgeS004G027082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G027082P08AtanMagnitude = N3.frac (4265095556982390356351) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (4265095556982390356351 : Int) * 1 ≤ (1 : Int) * 5329722035150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1064626478167609643649 rfl
  have hBridge6 : q11EdgeS004G027082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082P08AtanReduced = N3.frac (4265095556982390356351) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4265095556982390356351 : Int) * 5329722035150000000000 = (4265095556982390356351 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082P08AtanMagnitude = q11EdgeS004G027082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082P08AtanIndex_exact : atIdx q11EdgeS004G027082P08AtanReduced = q11EdgeS004G027082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G027082P08AtanReduced = N3.frac (4265095556982390356351) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt12 : (1 : Int) * 5329722035150000000000 ≤ (4265095556982390356351 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28791042420709122850808 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt24 : (3 : Int) * 5329722035150000000000 ≤ (4265095556982390356351 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18131598350409122850808 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt36 : (5 : Int) * 5329722035150000000000 ≤ (4265095556982390356351 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7472154280109122850808 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G027082P08AtanIndex]
theorem q11EdgeS004G027082P08AtanRatio_exact : (q11EdgeS004G027082P08AtanReduced - (q11EdgeS004G027082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082P08AtanReduced * ((q11EdgeS004G027082P08AtanIndex : Rat) / 4)) = q11EdgeS004G027082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G027082P08AtanReduced = N3.frac (4265095556982390356351) (5329722035150000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G027082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G027082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G027082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4265095556982390356351 : Int) * 4 - (3 : Int) * 5329722035150000000000) * (5329722035150000000000 : Int) = (267804030619890356351 : Int) * 5329722035150000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G027082P08AtanReduced - ((q11EdgeS004G027082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (267804030619890356351) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21318888140600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4265095556982390356351 : Int) * (3 : Int) * (21318888140600000000000 : Int) = (12795286670947171069053 : Int) * 5329722035150000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G027082P08AtanReduced * ((q11EdgeS004G027082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (12795286670947171069053) (21318888140600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21318888140600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21318888140600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 21318888140600000000000 + (12795286670947171069053 : Int) * 1) * (21318888140600000000000 : Int) = (34114174811547171069053 : Int) * 1 * 21318888140600000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082P08AtanReduced * ((q11EdgeS004G027082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34114174811547171069053) (21318888140600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21318888140600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34114174811547171069053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34114174811547171069053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (267804030619890356351 : Int) * 21318888140600000000000 * (34114174811547171069053 : Int) = (1071216122479561425404 : Int) * 5329722035150000000000 * (34114174811547171069053 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P08AtanReduced - ((q11EdgeS004G027082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P08AtanReduced * ((q11EdgeS004G027082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1071216122479561425404) (34114174811547171069053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082P08AtanRatio = N3.frac (1071216122479561425404) (34114174811547171069053) := rfl
  have hInt35 : (34114174811547171069053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34114174811547171069053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1071216122479561425404 : Int) * 34114174811547171069053 = (1071216122479561425404 : Int) * 34114174811547171069053 := rfl
  have hBridge38 : ((q11EdgeS004G027082P08AtanReduced - ((q11EdgeS004G027082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P08AtanReduced * ((q11EdgeS004G027082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082P08AtanDown_exact : rdn q11EdgeS004G027082P08AtanRatio = q11EdgeS004G027082P08AtanDown := by
  have hBridge1 : q11EdgeS004G027082P08AtanRatio = N3.frac (1071216122479561425404) (34114174811547171069053) := rfl
  have hInt2 : 0 < (34114174811547171069053 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34525665329 : Int) * 34114174811547171069053 ≤ (1071216122479561425404 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8918295109695811458067 rfl
  have hInt4 : (1071216122479561425404 : Int) * 1099511627776 < ((34525665329 : Int)+1) * 34114174811547171069053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25195879701851359610985 rfl
  have hBridge5 : (rdn q11EdgeS004G027082P08AtanRatio) = N3.frac (34525665329) 1099511627776 := root129_rdn_cert (34525665329 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34525665329 : Int) * 1099511627776 = (34525665329 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082P08AtanRatio) = q11EdgeS004G027082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082P08AtanUp_exact : rup q11EdgeS004G027082P08AtanRatio = q11EdgeS004G027082P08AtanUp := by
  have hBridge1 : q11EdgeS004G027082P08AtanRatio = N3.frac (1071216122479561425404) (34114174811547171069053) := rfl
  have hInt2 : 0 < (34114174811547171069053 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34525665330 : Int)-1) * 34114174811547171069053 < (1071216122479561425404 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8918295109695811458066 rfl
  have hInt4 : (1071216122479561425404 : Int) * 1099511627776 ≤ (34525665330 : Int) * 34114174811547171069053 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25195879701851359610986 rfl
  have hBridge5 : (rup q11EdgeS004G027082P08AtanRatio) = N3.frac (34525665330) 1099511627776 := root129_rup_cert (34525665330 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P08AtanUp = N3.frac (17262832665) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34525665330 : Int) * 549755813888 = (17262832665 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082P08AtanRatio) = q11EdgeS004G027082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082P08AtanH0 : Rat := ((8944556771433805287042887686970711588062229067569070928448862510881733963046383013776427512688193636756207285155052061133093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G027082P08AtanH1 : Rat := ((2465606512627305624175433521247489956541144574151694509992802156658668213954107557145238233517108667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G027082P08AtanH2 : Rat := ((1223563316675532497888805754407571698938580655258466562457862389022608232293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G027082P08AtanH3 : Rat := ((144577789558444379683232519724934347461627526797695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G027082P08AtanH4 : Rat := ((13287455821663229907663767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G027082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P08AtanP1 : Rat := ((1192021566410112678241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G027082P08AtanP2 : Rat := ((1420915414786818670074774299666005994854081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G027082P08AtanP3 : Rat := ((1693761818470458573572713416632813190720970405444014822898751521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G027082P08AtanP4 : Rat := ((2019000615978796949283538289511202469841504505465839377218127013310012167452482354561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G027082P08AtanP5 : Rat := ((2406692276842027912270279046423897076647849256080558857453480096318749096808041591285405371058805471807201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G027082P08AtanP6 : Rat := ((2868829097708354661957742932946042419521919304253662708240505564045987800905476175952006584622505459133281688045842820499813441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G027082P08AtanH6_exact : hsum (-q11EdgeS004G027082P08AtanDown ^ 2) 6 0 = q11EdgeS004G027082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge8 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (-1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082P08AtanH5_exact : hsum (-q11EdgeS004G027082P08AtanDown ^ 2) 5 1 = q11EdgeS004G027082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge8 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (-1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1192021566410112678241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH6)) = q11EdgeS004G027082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P08AtanDown ^ 2) 5 0 q11EdgeS004G027082P08AtanH6 q11EdgeS004G027082P08AtanH5 q11EdgeS004G027082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9eaefebd26c0f084 : q11EdgeS004G027082P08AtanH4 = N3.frac (13287455821663229907663767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanH4_exact : hsum (-q11EdgeS004G027082P08AtanDown ^ 2) 4 2 = q11EdgeS004G027082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge8 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (-1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P08AtanH4 = N3.frac (13287455821663229907663767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9eaefebd26c0f084
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1192021566410112678241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1192021566410112678241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH5) = N3.frac (-1192021566410112678241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1192021566410112678241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287455821663229907663767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH5)) = N3.frac (13287455821663229907663767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287455821663229907663767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287455821663229907663767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH5)) = q11EdgeS004G027082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P08AtanDown ^ 2) 4 1 q11EdgeS004G027082P08AtanH5 q11EdgeS004G027082P08AtanH4 q11EdgeS004G027082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e2ade7355a769832 : q11EdgeS004G027082P08AtanH3 = N3.frac (144577789558444379683232519724934347461627526797695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanH3_exact : hsum (-q11EdgeS004G027082P08AtanDown ^ 2) 3 3 = q11EdgeS004G027082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge8 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (-1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P08AtanH3 = N3.frac (144577789558444379683232519724934347461627526797695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2ade7355a769832
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P08AtanH4 = N3.frac (13287455821663229907663767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9eaefebd26c0f084
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1192021566410112678241 : Int) * (13287455821663229907663767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15838933902144174133182673425381640615684993847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH4) = N3.frac (-15838933902144174133182673425381640615684993847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15838933902144174133182673425381640615684993847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144577789558444379683232519724934347461627526797695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH4)) = N3.frac (144577789558444379683232519724934347461627526797695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144577789558444379683232519724934347461627526797695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144577789558444379683232519724934347461627526797695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH4)) = q11EdgeS004G027082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P08AtanDown ^ 2) 3 2 q11EdgeS004G027082P08AtanH4 q11EdgeS004G027082P08AtanH3 q11EdgeS004G027082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_523a331d801ab2c2 : q11EdgeS004G027082P08AtanH2 = N3.frac (1223563316675532497888805754407571698938580655258466562457862389022608232293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanH2_exact : hsum (-q11EdgeS004G027082P08AtanDown ^ 2) 2 4 = q11EdgeS004G027082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge8 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (-1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P08AtanH2 = N3.frac (1223563316675532497888805754407571698938580655258466562457862389022608232293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_523a331d801ab2c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P08AtanH3 = N3.frac (144577789558444379683232519724934347461627526797695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2ade7355a769832
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1192021566410112678241 : Int) * (144577789558444379683232519724934347461627526797695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-172339843177568502483882721454166505973137055267475104082141694635454495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH3) = N3.frac (-172339843177568502483882721454166505973137055267475104082141694635454495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-172339843177568502483882721454166505973137055267475104082141694635454495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223563316675532497888805754407571698938580655258466562457862389022608232293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH3)) = N3.frac (1223563316675532497888805754407571698938580655258466562457862389022608232293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223563316675532497888805754407571698938580655258466562457862389022608232293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223563316675532497888805754407571698938580655258466562457862389022608232293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH3)) = q11EdgeS004G027082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P08AtanDown ^ 2) 2 3 q11EdgeS004G027082P08AtanH3 q11EdgeS004G027082P08AtanH2 q11EdgeS004G027082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_43e964054bc66e22 : q11EdgeS004G027082P08AtanH1 = N3.frac (2465606512627305624175433521247489956541144574151694509992802156658668213954107557145238233517108667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanH1_exact : hsum (-q11EdgeS004G027082P08AtanDown ^ 2) 1 5 = q11EdgeS004G027082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge8 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (-1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P08AtanH1 = N3.frac (2465606512627305624175433521247489956541144574151694509992802156658668213954107557145238233517108667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_43e964054bc66e22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P08AtanH2 = N3.frac (1223563316675532497888805754407571698938580655258466562457862389022608232293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_523a331d801ab2c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1192021566410112678241 : Int) * (1223563316675532497888805754407571698938580655258466562457862389022608232293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1458513861345520990816549378342735824979149170239439296030900375995569322532278131282976894636613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH2) = N3.frac (-1458513861345520990816549378342735824979149170239439296030900375995569322532278131282976894636613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1458513861345520990816549378342735824979149170239439296030900375995569322532278131282976894636613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465606512627305624175433521247489956541144574151694509992802156658668213954107557145238233517108667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH2)) = N3.frac (2465606512627305624175433521247489956541144574151694509992802156658668213954107557145238233517108667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465606512627305624175433521247489956541144574151694509992802156658668213954107557145238233517108667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465606512627305624175433521247489956541144574151694509992802156658668213954107557145238233517108667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH2)) = q11EdgeS004G027082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P08AtanDown ^ 2) 1 4 q11EdgeS004G027082P08AtanH2 q11EdgeS004G027082P08AtanH1 q11EdgeS004G027082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e65ac0ee83f1b02f : q11EdgeS004G027082P08AtanH0 = N3.frac (8944556771433805287042887686970711588062229067569070928448862510881733963046383013776427512688193636756207285155052061133093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanH0_exact : hsum (-q11EdgeS004G027082P08AtanDown ^ 2) 0 6 = q11EdgeS004G027082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge8 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (-1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P08AtanH0 = N3.frac (8944556771433805287042887686970711588062229067569070928448862510881733963046383013776427512688193636756207285155052061133093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e65ac0ee83f1b02f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P08AtanH1 = N3.frac (2465606512627305624175433521247489956541144574151694509992802156658668213954107557145238233517108667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_43e964054bc66e22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1192021566410112678241 : Int) * (2465606512627305624175433521247489956541144574151694509992802156658668213954107557145238233517108667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2939056137332976114872244019724556490201504584188543509372159531610047241971725615293636427483949169197205730518003414747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH1) = N3.frac (-2939056137332976114872244019724556490201504584188543509372159531610047241971725615293636427483949169197205730518003414747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2939056137332976114872244019724556490201504584188543509372159531610047241971725615293636427483949169197205730518003414747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944556771433805287042887686970711588062229067569070928448862510881733963046383013776427512688193636756207285155052061133093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH1)) = N3.frac (8944556771433805287042887686970711588062229067569070928448862510881733963046383013776427512688193636756207285155052061133093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944556771433805287042887686970711588062229067569070928448862510881733963046383013776427512688193636756207285155052061133093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944556771433805287042887686970711588062229067569070928448862510881733963046383013776427512688193636756207285155052061133093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P08AtanDown ^ 2)) * q11EdgeS004G027082P08AtanH1)) = q11EdgeS004G027082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P08AtanDown ^ 2) 0 5 q11EdgeS004G027082P08AtanH1 q11EdgeS004G027082P08AtanH0 q11EdgeS004G027082P08AtanH1_exact hBridge33
theorem q11EdgeS004G027082P08AtanP0_exact : (q11EdgeS004G027082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G027082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f9dc00288e2c56c2 : q11EdgeS004G027082P08AtanP1 = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanP1_exact : (q11EdgeS004G027082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G027082P08AtanP1 = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9dc00288e2c56c2
  have hBridge2 : q11EdgeS004G027082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge10 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1192021566410112678241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P08AtanP0 * (q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1192021566410112678241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1192021566410112678241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P08AtanP0 * (q11EdgeS004G027082P08AtanDown ^ 2)) = q11EdgeS004G027082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P08AtanDown ^ 2) 0 q11EdgeS004G027082P08AtanP0 q11EdgeS004G027082P08AtanP1 q11EdgeS004G027082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b921f2627abbb3d3 : q11EdgeS004G027082P08AtanP2 = N3.frac (1420915414786818670074774299666005994854081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanP2_exact : (q11EdgeS004G027082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G027082P08AtanP2 = N3.frac (1420915414786818670074774299666005994854081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b921f2627abbb3d3
  have hBridge2 : q11EdgeS004G027082P08AtanP1 = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9dc00288e2c56c2
  have hBridge3 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge10 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1192021566410112678241 : Int) * (1192021566410112678241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1420915414786818670074774299666005994854081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P08AtanP1 * (q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (1420915414786818670074774299666005994854081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1420915414786818670074774299666005994854081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1420915414786818670074774299666005994854081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P08AtanP1 * (q11EdgeS004G027082P08AtanDown ^ 2)) = q11EdgeS004G027082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P08AtanDown ^ 2) 1 q11EdgeS004G027082P08AtanP1 q11EdgeS004G027082P08AtanP2 q11EdgeS004G027082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_35a2b830162f5847 : q11EdgeS004G027082P08AtanP3 = N3.frac (1693761818470458573572713416632813190720970405444014822898751521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanP3_exact : (q11EdgeS004G027082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G027082P08AtanP3 = N3.frac (1693761818470458573572713416632813190720970405444014822898751521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35a2b830162f5847
  have hBridge2 : q11EdgeS004G027082P08AtanP2 = N3.frac (1420915414786818670074774299666005994854081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b921f2627abbb3d3
  have hBridge3 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge10 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1420915414786818670074774299666005994854081 : Int) * (1192021566410112678241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1693761818470458573572713416632813190720970405444014822898751521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P08AtanP2 * (q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (1693761818470458573572713416632813190720970405444014822898751521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1693761818470458573572713416632813190720970405444014822898751521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1693761818470458573572713416632813190720970405444014822898751521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P08AtanP2 * (q11EdgeS004G027082P08AtanDown ^ 2)) = q11EdgeS004G027082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P08AtanDown ^ 2) 2 q11EdgeS004G027082P08AtanP2 q11EdgeS004G027082P08AtanP3 q11EdgeS004G027082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fbf2e59ba2d80fee : q11EdgeS004G027082P08AtanP4 = N3.frac (2019000615978796949283538289511202469841504505465839377218127013310012167452482354561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanP4_exact : (q11EdgeS004G027082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G027082P08AtanP4 = N3.frac (2019000615978796949283538289511202469841504505465839377218127013310012167452482354561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fbf2e59ba2d80fee
  have hBridge2 : q11EdgeS004G027082P08AtanP3 = N3.frac (1693761818470458573572713416632813190720970405444014822898751521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_35a2b830162f5847
  have hBridge3 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge10 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1693761818470458573572713416632813190720970405444014822898751521 : Int) * (1192021566410112678241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2019000615978796949283538289511202469841504505465839377218127013310012167452482354561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P08AtanP3 * (q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (2019000615978796949283538289511202469841504505465839377218127013310012167452482354561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2019000615978796949283538289511202469841504505465839377218127013310012167452482354561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2019000615978796949283538289511202469841504505465839377218127013310012167452482354561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P08AtanP3 * (q11EdgeS004G027082P08AtanDown ^ 2)) = q11EdgeS004G027082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P08AtanDown ^ 2) 3 q11EdgeS004G027082P08AtanP3 q11EdgeS004G027082P08AtanP4 q11EdgeS004G027082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ed28f200c710d5d : q11EdgeS004G027082P08AtanP5 = N3.frac (2406692276842027912270279046423897076647849256080558857453480096318749096808041591285405371058805471807201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanP5_exact : (q11EdgeS004G027082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G027082P08AtanP5 = N3.frac (2406692276842027912270279046423897076647849256080558857453480096318749096808041591285405371058805471807201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ed28f200c710d5d
  have hBridge2 : q11EdgeS004G027082P08AtanP4 = N3.frac (2019000615978796949283538289511202469841504505465839377218127013310012167452482354561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fbf2e59ba2d80fee
  have hBridge3 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge10 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2019000615978796949283538289511202469841504505465839377218127013310012167452482354561 : Int) * (1192021566410112678241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2406692276842027912270279046423897076647849256080558857453480096318749096808041591285405371058805471807201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P08AtanP4 * (q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (2406692276842027912270279046423897076647849256080558857453480096318749096808041591285405371058805471807201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2406692276842027912270279046423897076647849256080558857453480096318749096808041591285405371058805471807201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2406692276842027912270279046423897076647849256080558857453480096318749096808041591285405371058805471807201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P08AtanP4 * (q11EdgeS004G027082P08AtanDown ^ 2)) = q11EdgeS004G027082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P08AtanDown ^ 2) 4 q11EdgeS004G027082P08AtanP4 q11EdgeS004G027082P08AtanP5 q11EdgeS004G027082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_638f9afa1379e9ec : q11EdgeS004G027082P08AtanP6 = N3.frac (2868829097708354661957742932946042419521919304253662708240505564045987800905476175952006584622505459133281688045842820499813441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanP6_exact : (q11EdgeS004G027082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G027082P08AtanP6 = N3.frac (2868829097708354661957742932946042419521919304253662708240505564045987800905476175952006584622505459133281688045842820499813441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_638f9afa1379e9ec
  have hBridge2 : q11EdgeS004G027082P08AtanP5 = N3.frac (2406692276842027912270279046423897076647849256080558857453480096318749096808041591285405371058805471807201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ed28f200c710d5d
  have hBridge3 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34525665329 : Int) * (34525665329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1192021566410112678241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P08AtanDown ^ 2) = (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanDown) := pow_two q11EdgeS004G027082P08AtanDown
  have hBridge10 : (q11EdgeS004G027082P08AtanDown ^ 2) = N3.frac (1192021566410112678241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2406692276842027912270279046423897076647849256080558857453480096318749096808041591285405371058805471807201 : Int) * (1192021566410112678241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2868829097708354661957742932946042419521919304253662708240505564045987800905476175952006584622505459133281688045842820499813441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P08AtanP5 * (q11EdgeS004G027082P08AtanDown ^ 2)) = N3.frac (2868829097708354661957742932946042419521919304253662708240505564045987800905476175952006584622505459133281688045842820499813441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2868829097708354661957742932946042419521919304253662708240505564045987800905476175952006584622505459133281688045842820499813441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2868829097708354661957742932946042419521919304253662708240505564045987800905476175952006584622505459133281688045842820499813441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P08AtanP5 * (q11EdgeS004G027082P08AtanDown ^ 2)) = q11EdgeS004G027082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P08AtanDown ^ 2) 5 q11EdgeS004G027082P08AtanP5 q11EdgeS004G027082P08AtanP6 q11EdgeS004G027082P08AtanP5_exact hBridge19
def q11EdgeS004G027082P08AtanSeries : QI := ⟨((4853375424862938020423814895192623588810012969847420412833866898658348339869635100013963853934385712482431172262063720107437834001985119588356235191579669884551 : Rat) / (45045 * 2 ^ 520)), ((4853375425003557184559203022118287194794556571960617959908967354552156004690975066222978255649109435442036930438257047314534003201308371818905653043551588389241 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G027082P08AtanShifted : QI := ⟨((9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G027082P08AtanPositive : QI := ⟨((9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G027082P08AtanValue : QI := ⟨((371025638005 : Rat) / 549755813888), ((185512819003 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ec2dc3fe7b71232c : q11EdgeS004G027082P08AtanSeries.lo = N3.frac (4853375424862938020423814895192623588810012969847420412833866898658348339869635100013963853934385712482431172262063720107437834001985119588356235191579669884551) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68b312c40f5ca1fd : q11EdgeS004G027082P08AtanSeries.hi = N3.frac (4853375425003557184559203022118287194794556571960617959908967354552156004690975066222978255649109435442036930438257047314534003201308371818905653043551588389241) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanSeries_exact : atser q11EdgeS004G027082P08AtanRatio = q11EdgeS004G027082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082P08AtanRatio q11EdgeS004G027082P08AtanDown q11EdgeS004G027082P08AtanUp q11EdgeS004G027082P08AtanH0 q11EdgeS004G027082P08AtanP6 q11EdgeS004G027082P08AtanSeries
    q11EdgeS004G027082P08AtanDown_exact q11EdgeS004G027082P08AtanUp_exact q11EdgeS004G027082P08AtanH0_exact q11EdgeS004G027082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P08AtanDown = N3.frac (34525665329) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082P08AtanUp = N3.frac (17262832665) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G027082P08AtanH0 = N3.frac (8944556771433805287042887686970711588062229067569070928448862510881733963046383013776427512688193636756207285155052061133093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e65ac0ee83f1b02f
  have hBridge7 : q11EdgeS004G027082P08AtanP6 = N3.frac (2868829097708354661957742932946042419521919304253662708240505564045987800905476175952006584622505459133281688045842820499813441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_638f9afa1379e9ec
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34525665329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34525665329 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G027082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34525665329 : Int) * (8944556771433805287042887686970711588062229067569070928448862510881733963046383013776427512688193636756207285155052061133093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (308816773606764308817393520350085702114418632412625470467088732141437367507352273237595332732300474632192205890614997336252817444632597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanH0) = N3.frac (308816773606764308817393520350085702114418632412625470467088732141437367507352273237595332732300474632192205890614997336252817444632597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34525665329 : Int) * (2868829097708354661957742932946042419521919304253662708240505564045987800905476175952006584622505459133281688045842820499813441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (99048233313575693905989960443109948591451202078406484787159465546014149979279153614301697306680941283511169966954949230313979370901887089 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanP6) = N3.frac (99048233313575693905989960443109948591451202078406484787159465546014149979279153614301697306680941283511169966954949230313979370901887089) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (99048233313575693905989960443109948591451202078406484787159465546014149979279153614301697306680941283511169966954949230313979370901887089 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (99048233313575693905989960443109948591451202078406484787159465546014149979279153614301697306680941283511169966954949230313979370901887089 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanP6) / (13 : Rat)) = N3.frac (99048233313575693905989960443109948591451202078406484787159465546014149979279153614301697306680941283511169966954949230313979370901887089) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((308816773606764308817393520350085702114418632412625470467088732141437367507352273237595332732300474632192205890614997336252817444632597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (99048233313575693905989960443109948591451202078406484787159465546014149979279153614301697306680941283511169966954949230313979370901887089 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4853375424862938020423814895192623588810012969847420412833866898658348339869635100013963853934385712482431172262063720107437834001985119588356235191579669884551 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanH0) - ((q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanP6) / (13 : Rat))) = N3.frac (4853375424862938020423814895192623588810012969847420412833866898658348339869635100013963853934385712482431172262063720107437834001985119588356235191579669884551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((308816773606764308817393520350085702114418632412625470467088732141437367507352273237595332732300474632192205890614997336252817444632597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (99048233313575693905989960443109948591451202078406484787159465546014149979279153614301697306680941283511169966954949230313979370901887089 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4853375424862938021110219152055703147578523395718172356572623729061705279444650196247841913290790247029541934597362643202170241872982917754432112231929747411321 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanH0) + ((q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanP6) / (13 : Rat))) = N3.frac (4853375424862938021110219152055703147578523395718172356572623729061705279444650196247841913290790247029541934597362643202170241872982917754432112231929747411321) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17262832665 : Int) * 1099511627776 - (34525665329 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G027082P08AtanUp - q11EdgeS004G027082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4853375424862938021110219152055703147578523395718172356572623729061705279444650196247841913290790247029541934597362643202170241872982917754432112231929747411321 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4853375425003557184559203022118287194794556571960617959908967354552156004690975066222978255649109435442036930438257047314534003201308371818905653043551588389241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanH0) + ((q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P08AtanUp - q11EdgeS004G027082P08AtanDown)) = N3.frac (4853375425003557184559203022118287194794556571960617959908967354552156004690975066222978255649109435442036930438257047314534003201308371818905653043551588389241) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G027082P08AtanSeries.lo = N3.frac (4853375424862938020423814895192623588810012969847420412833866898658348339869635100013963853934385712482431172262063720107437834001985119588356235191579669884551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec2dc3fe7b71232c
  have hBridge52 : q11EdgeS004G027082P08AtanSeries.hi = N3.frac (4853375425003557184559203022118287194794556571960617959908967354552156004690975066222978255649109435442036930438257047314534003201308371818905653043551588389241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68b312c40f5ca1fd
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4853375424862938020423814895192623588810012969847420412833866898658348339869635100013963853934385712482431172262063720107437834001985119588356235191579669884551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4853375424862938020423814895192623588810012969847420412833866898658348339869635100013963853934385712482431172262063720107437834001985119588356235191579669884551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanH0) - ((q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanP6) / (13 : Rat))) = q11EdgeS004G027082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4853375425003557184559203022118287194794556571960617959908967354552156004690975066222978255649109435442036930438257047314534003201308371818905653043551588389241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4853375425003557184559203022118287194794556571960617959908967354552156004690975066222978255649109435442036930438257047314534003201308371818905653043551588389241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanH0) + ((q11EdgeS004G027082P08AtanDown * q11EdgeS004G027082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P08AtanUp - q11EdgeS004G027082P08AtanDown)) = q11EdgeS004G027082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1155ca097408b3f5 : q11EdgeS004G027082P08AtanShifted.lo = N3.frac (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59837403034ce26a : q11EdgeS004G027082P08AtanShifted.hi = N3.frac (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanShifted_exact : atanS q11EdgeS004G027082P08AtanReduced = q11EdgeS004G027082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082P08AtanReduced q11EdgeS004G027082P08AtanRatio q11EdgeS004G027082P08AtanIndex q11EdgeS004G027082P08AtanSeries q11EdgeS004G027082P08AtanShifted
    q11EdgeS004G027082P08AtanIndex_exact q11EdgeS004G027082P08AtanRatio_exact q11EdgeS004G027082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082P08AtanSeries.lo = N3.frac (4853375424862938020423814895192623588810012969847420412833866898658348339869635100013963853934385712482431172262063720107437834001985119588356235191579669884551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec2dc3fe7b71232c
  have hBridge9 : q11EdgeS004G027082P08AtanSeries.hi = N3.frac (4853375425003557184559203022118287194794556571960617959908967354552156004690975066222978255649109435442036930438257047314534003201308371818905653043551588389241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68b312c40f5ca1fd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4853375424862938020423814895192623588810012969847420412833866898658348339869635100013963853934385712482431172262063720107437834001985119588356235191579669884551 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G027082P08AtanSeries.lo) = N3.frac (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4853375425003557184559203022118287194794556571960617959908967354552156004690975066222978255649109435442036930438257047314534003201308371818905653043551588389241 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G027082P08AtanSeries.hi) = N3.frac (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082P08AtanShifted.lo = N3.frac (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1155ca097408b3f5
  have hBridge21 : q11EdgeS004G027082P08AtanShifted.hi = N3.frac (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59837403034ce26a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G027082P08AtanSeries.lo) = q11EdgeS004G027082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G027082P08AtanSeries.hi) = q11EdgeS004G027082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_01aa847dbb1bc84b : q11EdgeS004G027082P08AtanPositive.lo = N3.frac (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79c58604cfa47066 : q11EdgeS004G027082P08AtanPositive.hi = N3.frac (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P08AtanPositive_exact : atanP q11EdgeS004G027082P08AtanMagnitude = q11EdgeS004G027082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082P08AtanMagnitude q11EdgeS004G027082P08AtanReduced q11EdgeS004G027082P08AtanShifted q11EdgeS004G027082P08AtanPositive
    q11EdgeS004G027082P08AtanReduced_exact q11EdgeS004G027082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P08AtanMagnitude = N3.frac (4265095556982390356351) (5329722035150000000000) := rfl
  have hInt5 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (4265095556982390356351 : Int) * 1 ≤ (1 : Int) * 5329722035150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1064626478167609643649 rfl
  have hBridge8 : q11EdgeS004G027082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P08AtanShifted.lo = N3.frac (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1155ca097408b3f5
  have hBridge10 : q11EdgeS004G027082P08AtanShifted.hi = N3.frac (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59837403034ce26a
  have hBridge11 : q11EdgeS004G027082P08AtanPositive.lo = N3.frac (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01aa847dbb1bc84b
  have hBridge12 : q11EdgeS004G027082P08AtanPositive.hi = N3.frac (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79c58604cfa47066
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G027082P08AtanShifted.lo = q11EdgeS004G027082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G027082P08AtanShifted.hi = q11EdgeS004G027082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G027082P08AtanValue_exact : atanI q11EdgeS004G027082P08AtanArgument = q11EdgeS004G027082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082P08AtanArgument q11EdgeS004G027082P08AtanMagnitude q11EdgeS004G027082P08AtanPositive q11EdgeS004G027082P08AtanValue
    q11EdgeS004G027082P08AtanMagnitude_exact q11EdgeS004G027082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P08AtanArgument = N3.frac (4265095556982390356351) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (0 : Int) * 5329722035150000000000 ≤ (4265095556982390356351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4265095556982390356351 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P08AtanPositive.lo = N3.frac (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01aa847dbb1bc84b
  have hBridge10 : q11EdgeS004G027082P08AtanPositive.hi = N3.frac (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79c58604cfa47066
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (742051276010 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2104076015840130219410049631786396767790385398346544669574966746903407637880751252827701515607620749379541100031316629916194770203322406368646086571768952951779390051355459584 rfl
  have hInt13 : (9951270071868638930359770013510258214977028831799841290106689115994766015052620567998458147553870626118415895374373997029401079700494433765773485495853820703472777379785638359 : Int) * 1099511627776 < ((742051276010 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12640911977428040834064363357573523613369478698054440674652519220685627048024105279643988615274414526506627968621277709944824361907618346640072265954575239048220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G027082P08AtanPositive.lo) = N3.frac (742051276010) 1099511627776 := root129_rdn_cert (742051276010 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((742051276012 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2104076104027118973871963258407412165872548640750453424790794153126393374198261155305599326816437238473362551154984555049089388848433598272437634202117990257545094519718936575 rfl
  have hInt17 : (9951270071882049418897558455380561870915198641414071276851670053231674475755938855797198610625960530082795788456324274111994265637673797002743480787248582419834652775769013801 : Int) * 1099511627776 ≤ (742051276012 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12640911889241052079602449730952508215287315455650531919436691814462641311706595377166090804065598037412806517497609784811929743262507154736280718324226201742454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G027082P08AtanPositive.hi) = N3.frac (742051276012) 1099511627776 := root129_rup_cert (742051276012 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082P08AtanValue.lo = N3.frac (371025638005) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G027082P08AtanValue.hi = N3.frac (185512819003) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (742051276010 : Int) * 549755813888 = (371025638005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082P08AtanPositive.lo) = q11EdgeS004G027082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (742051276012 : Int) * 274877906944 = (185512819003 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082P08AtanPositive.hi) = q11EdgeS004G027082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082P08 : EV := ⟨⟨((-31940180193 : Rat) / 1099511627776), ((-31940180189 : Rat) / 1099511627776)⟩, ⟨((253355110067 : Rat) / 2199023255552), ((253355110071 : Rat) / 2199023255552)⟩, ⟨((371025638005 : Rat) / 549755813888), ((185512819003 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G027082P08AtU_exact : edge q11EdgeS004G027082P08U q11EdgeS004G027082Y = q11EdgeS004G027082P08 := by
  refine q11Edge082_exact q11EdgeS004G027082P08U q11EdgeS004G027082Y q11EdgeS004G027082P08LogArgument q11EdgeS004G027082P08AtanArgument q11EdgeS004G027082P08LogValue q11EdgeS004G027082P08AtanValue q11EdgeS004G027082P08
    q11EdgeS004G027082P08LogArgument_exact q11EdgeS004G027082P08AtanArgument_exact q11EdgeS004G027082P08LogValue_exact q11EdgeS004G027082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P08U = N3.frac (4265095556982390356351) (6083348409525503245000) := rfl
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
  have hInt17 : 0 < (6083348409525503245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6083348409525503244999 rfl
  have hInt18 : (0 : Int) * 6083348409525503245000 ≤ (4265095556982390356351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4265095556982390356351 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082P08LogValue.lo = N3.frac (253355110067) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G027082P08LogValue.hi = N3.frac (253355110071) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (253355110067 : Int) * (2199023255552 : Int) = (253355110067 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.lo) = N3.frac (253355110067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (253355110071 : Int) * (2199023255552 : Int) = (253355110071 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.hi) = N3.frac (253355110071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082P08AtanValue.lo = N3.frac (371025638005) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G027082P08AtanValue.hi = N3.frac (185512819003) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((253355110067 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1945668145485 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1945668145485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2675484924834370694678208053248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4265095556982390356351 : Int) * (-1945668145485 : Int) * (2675484924834370694678208053248000 : Int) = (-1659692112534048117488759692345047 : Int) * 6083348409525503245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1659692112534048117488759692345047) (2675484924834370694678208053248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (371025638005 : Int) * (5225556493817130263043375104 : Int) = (3089786747626305915430859375 : Int) * 1216669681905100649 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082P08AtanValue.lo) = N3.frac (3089786747626305915430859375) (5225556493817130263043375104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2675484924834370694678208053248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2675484924834370694678208053248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1659692112534048117488759692345047 : Int) * 5225556493817130263043375104 + (3089786747626305915430859375 : Int) * 2675484924834370694678208053248000) * (2675484924834370694678208053248000 : Int) = (-77721297749379488788159692345047 : Int) * 2675484924834370694678208053248000 * 5225556493817130263043375104 := rfl
  have hBridge57 : ((q11EdgeS004G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P08AtanValue.lo)) = N3.frac (-77721297749379488788159692345047) (2675484924834370694678208053248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((253355110071 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1945668145481 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1945668145481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4265095556982390356351 : Int) * (-1945668145481 : Int) * (13377424624171853473391040266240000 : Int) = (-8298460562653180205215868900299831 : Int) * 6083348409525503245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.hi) - (1 : Rat))) = N3.frac (-8298460562653180205215868900299831) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2612778246908565131521687552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (185512819003 : Int) * (2612778246908565131521687552 : Int) = (1544893373817316803055390625 : Int) * 1216669681905100649 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082P08AtanValue.hi) = N3.frac (1544893373817316803055390625) (2612778246908565131521687552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2612778246908565131521687552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8298460562653180205215868900299831 : Int) * 2612778246908565131521687552 + (1544893373817316803055390625 : Int) * 13377424624171853473391040266240000) * (13377424624171853473391040266240000 : Int) = (-388606488708518173572268900299831 : Int) * 13377424624171853473391040266240000 * 2612778246908565131521687552 := rfl
  have hBridge77 : ((q11EdgeS004G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P08AtanValue.hi)) = N3.frac (-388606488708518173572268900299831) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2675484924834370694678208053248000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-31940180193 : Int) * 2675484924834370694678208053248000 ≤ (-77721297749379488788159692345047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1581453656364346405350865295638528 rfl
  have hInt80 : (-77721297749379488788159692345047 : Int) * 1099511627776 < ((-31940180193 : Int)+1) * 2675484924834370694678208053248000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1094031268470024289327342757609471 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P08AtanValue.lo))) = N3.frac (-31940180193) 1099511627776 := root129_rdn_cert (-31940180193 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13377424624171853473391040266240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-31940180189 : Int)-1) * 13377424624171853473391040266240000 < (-388606488708518173572268900299831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9973448445063313093002536517894143 rfl
  have hInt84 : (-388606488708518173572268900299831 : Int) * 1099511627776 ≤ (-31940180189 : Int) * 13377424624171853473391040266240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3403976179108540380388503748345856 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P08AtanValue.hi))) = N3.frac (-31940180189) 1099511627776 := root129_rup_cert (-31940180189 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082P08.g.lo = N3.frac (-31940180193) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-31940180193 : Int) * 1099511627776 = (-31940180193 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P08AtanValue.lo))) = q11EdgeS004G027082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082P08.g.hi = N3.frac (-31940180189) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-31940180189 : Int) * 1099511627776 = (-31940180189 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P08AtanValue.hi))) = q11EdgeS004G027082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082P08.l.lo = N3.frac (253355110067) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (253355110067 : Int) * 2199023255552 = (253355110067 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.lo) = q11EdgeS004G027082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082P08.l.hi = N3.frac (253355110071) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (253355110071 : Int) * 2199023255552 = (253355110071 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P08LogValue.hi) = q11EdgeS004G027082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082P08.a.lo = N3.frac (371025638005) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (371025638005 : Int) * 549755813888 = (371025638005 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G027082P08AtanValue.lo = q11EdgeS004G027082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082P08.a.hi = N3.frac (185512819003) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (185512819003 : Int) * 274877906944 = (185512819003 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G027082P08AtanValue.hi = q11EdgeS004G027082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082P08_exact : edge (q11EdgeS004G027082X - pinnedEdge 8) q11EdgeS004G027082Y = q11EdgeS004G027082P08 := by
  rw [q11EdgeS004G027082P08U_exact]
  exact q11EdgeS004G027082P08AtU_exact

end Li2Lean.P0.Q11Data
end
