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
def q11EdgeS004G027082F01U : Rat := ((20994303683177524280101 : Rat) / 6083348409525503245000)
def q11EdgeS004G027082F01LogArgument : Rat := ((469166724113444819619646710693991378304570201 : Rat) / 37007127871676469940066328070505530025000000)
def q11EdgeS004G027082F01AtanArgument : Rat := ((20994303683177524280101 : Rat) / 5329722035150000000000)
theorem q11EdgeS004G027082F01U_exact : q11EdgeS004G027082X + frequencyEdge 1 = q11EdgeS004G027082F01U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 2 + (3 : Int) * 6083348409525503245000) * (6083348409525503245000 : Int) = (20994303683177524280101 : Int) * 6083348409525503245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G027082X + frequencyEdge 1) = N3.frac (20994303683177524280101) (6083348409525503245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082F01U = N3.frac (20994303683177524280101) (6083348409525503245000) := rfl
  have hInt9 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20994303683177524280101 : Int) * 6083348409525503245000 = (20994303683177524280101 : Int) * 6083348409525503245000 := rfl
  have hBridge12 : (q11EdgeS004G027082X + frequencyEdge 1) = q11EdgeS004G027082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082F01LogArgument_exact : q11EdgeS004G027082F01U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082F01LogArgument := by
  have hBridge1 : q11EdgeS004G027082F01U = N3.frac (20994303683177524280101) (6083348409525503245000) := rfl
  have hInt2 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20994303683177524280101 : Int) * (20994303683177524280101 : Int) * (37007127871676469940066328070505530025000000 : Int) = (440760787141481361784124210693991378304570201 : Int) * 6083348409525503245000 * 6083348409525503245000 := rfl
  have hBridge6 : (q11EdgeS004G027082F01U * q11EdgeS004G027082F01U) = N3.frac (440760787141481361784124210693991378304570201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01U ^ 2) = (q11EdgeS004G027082F01U * q11EdgeS004G027082F01U) := pow_two q11EdgeS004G027082F01U
  have hBridge8 : (q11EdgeS004G027082F01U ^ 2) = N3.frac (440760787141481361784124210693991378304570201) (37007127871676469940066328070505530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((440760787141481361784124210693991378304570201 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 37007127871676469940066328070505530025000000) * (37007127871676469940066328070505530025000000 : Int) = (469166724113444819619646710693991378304570201 : Int) * 37007127871676469940066328070505530025000000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082F01U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (469166724113444819619646710693991378304570201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082F01LogArgument = N3.frac (469166724113444819619646710693991378304570201) (37007127871676469940066328070505530025000000) := rfl
  have hInt23 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (469166724113444819619646710693991378304570201 : Int) * 37007127871676469940066328070505530025000000 = (469166724113444819619646710693991378304570201 : Int) * 37007127871676469940066328070505530025000000 := rfl
  have hBridge26 : ((q11EdgeS004G027082F01U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082F01AtanArgument_exact : q11EdgeS004G027082F01U / q11EdgeS004G027082Y = q11EdgeS004G027082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G027082F01U = N3.frac (20994303683177524280101) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20994303683177524280101 : Int) * 1216669681905100649 * (5329722035150000000000 : Int) = (20994303683177524280101 : Int) * 6083348409525503245000 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082F01U / q11EdgeS004G027082Y) = N3.frac (20994303683177524280101) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082F01AtanArgument = N3.frac (20994303683177524280101) (5329722035150000000000) := rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20994303683177524280101 : Int) * 5329722035150000000000 = (20994303683177524280101 : Int) * 5329722035150000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082F01U / q11EdgeS004G027082Y) = q11EdgeS004G027082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082F01LogK : Int := 4
def q11EdgeS004G027082F01LogDown : Rat := ((435603809823 : Rat) / 549755813888)
def q11EdgeS004G027082F01LogUp : Rat := ((871207619647 : Rat) / 1099511627776)
def q11EdgeS004G027082F01LogY : Rat := ((-114152004065 : Rat) / 985359623711)
theorem q11EdgeS004G027082F01LogK_exact : logRed q11EdgeS004G027082F01LogArgument = q11EdgeS004G027082F01LogK := by
  have hBridge1 : q11EdgeS004G027082F01LogArgument = N3.frac (469166724113444819619646710693991378304570201) (37007127871676469940066328070505530025000000) := rfl
  have hInt2 : (37007127871676469940066328070505530025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16341607517013920406630249362989342615469801 : Int) * 469166724113444819619646710693991378304570201 + (-207174641925481150750705220177641802588403240 : Int) * 37007127871676469940066328070505530025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082F01LogArgument.num = (469166724113444819619646710693991378304570201 : Int) ∧ q11EdgeS004G027082F01LogArgument.den = (37007127871676469940066328070505530025000000 : Nat) := N3.canonical hInt2 (16341607517013920406630249362989342615469801) (-207174641925481150750705220177641802588403240) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 469166724113444819619646710693991378304570201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (469166724113444819619646710693991378304570201 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 469166724113444819619646710693991378304570201 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37007127871676469940066328070505530025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37007127871676469940066328070505530025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37007127871676469940066328070505530025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (592114045946823519041061249128088480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (469166724113444819619646710693991378304570201 : Int) * 1 * (592114045946823519041061249128088480400000000 : Int) = (469166724113444819619646710693991378304570201 : Int) * 37007127871676469940066328070505530025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082F01LogArgument / pow2z (4 : Int)) = N3.frac (469166724113444819619646710693991378304570201) (592114045946823519041061249128088480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (592114045946823519041061249128088480400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592114045946823519041061249128088480399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (469166724113444819619646710693991378304570201 : Int) * 3 ≤ (4 : Int) * 592114045946823519041061249128088480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 960956011446959617305304864430379786686289397 rfl
  have hBridge42 : (q11EdgeS004G027082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (592114045946823519041061249128088480400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592114045946823519041061249128088480399999999 rfl
  have hInt45 : (2 : Int) * 592114045946823519041061249128088480400000000 ≤ (469166724113444819619646710693991378304570201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223272080446687420776817633825797174113710603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G027082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G027082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 469166724113444819619646710693991378304570201 : Int) - (Nat.log2 37007127871676469940066328070505530025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G027082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G027082F01LogDown_exact : rdn (q11EdgeS004G027082F01LogArgument / pow2z q11EdgeS004G027082F01LogK) = q11EdgeS004G027082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G027082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G027082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F01LogArgument = N3.frac (469166724113444819619646710693991378304570201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (592114045946823519041061249128088480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (469166724113444819619646710693991378304570201 : Int) * 1 * (592114045946823519041061249128088480400000000 : Int) = (469166724113444819619646710693991378304570201 : Int) * 37007127871676469940066328070505530025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F01LogArgument / pow2z q11EdgeS004G027082F01LogK) = N3.frac (469166724113444819619646710693991378304570201) (592114045946823519041061249128088480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (592114045946823519041061249128088480400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871207619646 : Int) * 592114045946823519041061249128088480400000000 ≤ (469166724113444819619646710693991378304570201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12831788140328678621249014810466863173502976 rfl
  have hInt18 : (469166724113444819619646710693991378304570201 : Int) * 1099511627776 < ((871207619646 : Int)+1) * 592114045946823519041061249128088480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579282257806494840419812234317621617226497023 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082F01LogArgument / pow2z q11EdgeS004G027082F01LogK)) = N3.frac (871207619646) 1099511627776 := root129_rdn_cert (871207619646 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082F01LogDown = N3.frac (435603809823) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871207619646 : Int) * 549755813888 = (435603809823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082F01LogArgument / pow2z q11EdgeS004G027082F01LogK)) = q11EdgeS004G027082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082F01LogUp_exact : rup (q11EdgeS004G027082F01LogArgument / pow2z q11EdgeS004G027082F01LogK) = q11EdgeS004G027082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G027082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G027082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F01LogArgument = N3.frac (469166724113444819619646710693991378304570201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (592114045946823519041061249128088480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (469166724113444819619646710693991378304570201 : Int) * 1 * (592114045946823519041061249128088480400000000 : Int) = (469166724113444819619646710693991378304570201 : Int) * 37007127871676469940066328070505530025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F01LogArgument / pow2z q11EdgeS004G027082F01LogK) = N3.frac (469166724113444819619646710693991378304570201) (592114045946823519041061249128088480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (592114045946823519041061249128088480400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871207619647 : Int)-1) * 592114045946823519041061249128088480400000000 < (469166724113444819619646710693991378304570201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12831788140328678621249014810466863173502975 rfl
  have hInt18 : (469166724113444819619646710693991378304570201 : Int) * 1099511627776 ≤ (871207619647 : Int) * 592114045946823519041061249128088480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579282257806494840419812234317621617226497024 rfl
  have hBridge19 : (rup (q11EdgeS004G027082F01LogArgument / pow2z q11EdgeS004G027082F01LogK)) = N3.frac (871207619647) 1099511627776 := root129_rup_cert (871207619647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082F01LogUp = N3.frac (871207619647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871207619647 : Int) * 1099511627776 = (871207619647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082F01LogArgument / pow2z q11EdgeS004G027082F01LogK)) = q11EdgeS004G027082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082F01LogY_exact : logCoordinate q11EdgeS004G027082F01LogDown = q11EdgeS004G027082F01LogY := by
  have hBridge1 : q11EdgeS004G027082F01LogDown = N3.frac (435603809823) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435603809823 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114152004065 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082F01LogDown - (1 : Rat)) = N3.frac (-114152004065) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435603809823 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985359623711 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082F01LogDown + (1 : Rat)) = N3.frac (985359623711) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114152004065 : Int) * 549755813888 * (985359623711 : Int) = (-114152004065 : Int) * 549755813888 * (985359623711 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082F01LogDown - (1 : Rat)) / (q11EdgeS004G027082F01LogDown + (1 : Rat))) = N3.frac (-114152004065) (985359623711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082F01LogDown = ((q11EdgeS004G027082F01LogDown - (1 : Rat)) / (q11EdgeS004G027082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082F01LogDown = N3.frac (-114152004065) (985359623711) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt23 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114152004065 : Int) * 985359623711 = (-114152004065 : Int) * 985359623711 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082F01LogDown = q11EdgeS004G027082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082F01LogH0 : Rat := ((54606258916854093945940829486388985185991335262342429527390267451207674276497917133949709891415147750173716419449489273588 : Rat) / 54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863)
def q11EdgeS004G027082F01LogH1 : Rat := ((18814563075301993635010371962801720099822913902450012118590333631165220660038117832155327025467061 : Rat) / 55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303)
def q11EdgeS004G027082F01LogH2 : Rat := ((58223200514331645788274672243021549779381960549496770689437580031641729568 : Rat) / 288322894468655596157733975783544539086037438888186602749237400175804734715)
def q11EdgeS004G027082F01LogH3 : Rat := ((8573944248900354438268876619561461899539645482669 : Rat) / 59390858040192140462215683600934807454981418606783)
def q11EdgeS004G027082F01LogH4 : Rat := ((981595053520656421476796 : Rat) / 8738402292358951620703689)
def q11EdgeS004G027082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082F01LogP1 : Rat := ((13030680032055776524225 : Rat) / 970933588039883513411521)
def q11EdgeS004G027082F01LogP2 : Rat := ((169798622097817133104949254571054622011850625 : Rat) / 942712032384002229558979104776742975475895533441)
def q11EdgeS004G027082F01LogP3 : Rat := ((2212591514440610444096958929556574439796107726662662204622393890625 : Rat) / 915310776090970146532488812011252505035039488533925723013452064050173761)
def q11EdgeS004G027082F01LogP4 : Rat := ((28831572066317312827990121141055911204955969447893369796411035827465092359817937312890625 : Rat) / 888705976001576068387609023725515439215060630162459566991925847690052083822825212699093949300481)
def q11EdgeS004G027082F01LogP5 : Rat := ((375694990417338112921390103151505611783869600197268873841253974237052379648003304542860850984621975350087890625 : Rat) / 862874481991696862447272323241162511322085877785360309784490544164826150562438969085877115197671040426118915979836241601)
def q11EdgeS004G027082F01LogP6 : Rat := ((4895561209774594055371543004934120146817118700583261223517999332052046049115730327122702532368556044068534368522769030087324462890625 : Rat) / 837793816828254086839247655026817788458736525850222876567391842435110133621215337429522161826812697562202734840792361262318383290702814292885121)
theorem q11EdgeS004G027082F01LogH6_exact : hsum (q11EdgeS004G027082F01LogY ^ 2) 6 0 = q11EdgeS004G027082F01LogH6 := by
  have hBridge1 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt2 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge6 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge8 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082F01LogH5_exact : hsum (q11EdgeS004G027082F01LogY ^ 2) 5 1 = q11EdgeS004G027082F01LogH5 := by
  have hBridge1 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt2 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge6 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge8 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13030680032055776524225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 970933588039883513411521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH6)) = q11EdgeS004G027082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F01LogY ^ 2) 5 0 q11EdgeS004G027082F01LogH6 q11EdgeS004G027082F01LogH5 q11EdgeS004G027082F01LogH6_exact hBridge32
theorem q11EdgeS004G027082F01LogH4_exact : hsum (q11EdgeS004G027082F01LogY ^ 2) 4 2 = q11EdgeS004G027082F01LogH4 := by
  have hBridge1 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt2 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge6 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge8 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F01LogH4 = N3.frac (981595053520656421476796) (8738402292358951620703689) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13030680032055776524225 : Int) * (1 : Int) * (970933588039883513411521 : Int) = (1184607275641434229475 : Int) * 970933588039883513411521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH5) = N3.frac (1184607275641434229475) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8738402292358951620703689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 970933588039883513411521 + (1184607275641434229475 : Int) * 9) * (8738402292358951620703689 : Int) = (981595053520656421476796 : Int) * 9 * 970933588039883513411521 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH5)) = N3.frac (981595053520656421476796) (8738402292358951620703689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8738402292358951620703689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8738402292358951620703689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (981595053520656421476796 : Int) * 8738402292358951620703689 = (981595053520656421476796 : Int) * 8738402292358951620703689 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH5)) = q11EdgeS004G027082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F01LogY ^ 2) 4 1 q11EdgeS004G027082F01LogH5 q11EdgeS004G027082F01LogH4 q11EdgeS004G027082F01LogH5_exact hBridge32
theorem q11EdgeS004G027082F01LogH3_exact : hsum (q11EdgeS004G027082F01LogY ^ 2) 3 3 = q11EdgeS004G027082F01LogH3 := by
  have hBridge1 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt2 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge6 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge8 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F01LogH3 = N3.frac (8573944248900354438268876619561461899539645482669) (59390858040192140462215683600934807454981418606783) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F01LogH4 = N3.frac (981595053520656421476796) (8738402292358951620703689) := rfl
  have hInt19 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8738402292358951620703689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8484408291456020066030811942990686779283059800969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13030680032055776524225 : Int) * (981595053520656421476796 : Int) * (8484408291456020066030811942990686779283059800969 : Int) = (12790851063476338891152096652967874322369383100 : Int) * 970933588039883513411521 * 8738402292358951620703689 := rfl
  have hBridge23 : ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH4) = N3.frac (12790851063476338891152096652967874322369383100) (8484408291456020066030811942990686779283059800969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8484408291456020066030811942990686779283059800969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59390858040192140462215683600934807454981418606783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8484408291456020066030811942990686779283059800969 + (12790851063476338891152096652967874322369383100 : Int) * 7) * (59390858040192140462215683600934807454981418606783 : Int) = (8573944248900354438268876619561461899539645482669 : Int) * 7 * 8484408291456020066030811942990686779283059800969 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH4)) = N3.frac (8573944248900354438268876619561461899539645482669) (59390858040192140462215683600934807454981418606783) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59390858040192140462215683600934807454981418606783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59390858040192140462215683600934807454981418606783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8573944248900354438268876619561461899539645482669 : Int) * 59390858040192140462215683600934807454981418606783 = (8573944248900354438268876619561461899539645482669 : Int) * 59390858040192140462215683600934807454981418606783 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH4)) = q11EdgeS004G027082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F01LogY ^ 2) 3 2 q11EdgeS004G027082F01LogH4 q11EdgeS004G027082F01LogH3 q11EdgeS004G027082F01LogH4_exact hBridge32
theorem q11EdgeS004G027082F01LogH2_exact : hsum (q11EdgeS004G027082F01LogY ^ 2) 2 4 = q11EdgeS004G027082F01LogH2 := by
  have hBridge1 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt2 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge6 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge8 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F01LogH2 = N3.frac (58223200514331645788274672243021549779381960549496770689437580031641729568) (288322894468655596157733975783544539086037438888186602749237400175804734715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F01LogH3 = N3.frac (8573944248900354438268876619561461899539645482669) (59390858040192140462215683600934807454981418606783) := rfl
  have hInt19 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59390858040192140462215683600934807454981418606783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57664578893731119231546795156708907817207487777637320549847480035160946943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13030680032055776524225 : Int) * (8573944248900354438268876619561461899539645482669 : Int) * (57664578893731119231546795156708907817207487777637320549847480035160946943 : Int) = (111724324120105311345575417262528392434894554371890027918019999296156525 : Int) * 970933588039883513411521 * 59390858040192140462215683600934807454981418606783 := rfl
  have hBridge23 : ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH3) = N3.frac (111724324120105311345575417262528392434894554371890027918019999296156525) (57664578893731119231546795156708907817207487777637320549847480035160946943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57664578893731119231546795156708907817207487777637320549847480035160946943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (288322894468655596157733975783544539086037438888186602749237400175804734715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57664578893731119231546795156708907817207487777637320549847480035160946943 + (111724324120105311345575417262528392434894554371890027918019999296156525 : Int) * 5) * (288322894468655596157733975783544539086037438888186602749237400175804734715 : Int) = (58223200514331645788274672243021549779381960549496770689437580031641729568 : Int) * 5 * 57664578893731119231546795156708907817207487777637320549847480035160946943 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH3)) = N3.frac (58223200514331645788274672243021549779381960549496770689437580031641729568) (288322894468655596157733975783544539086037438888186602749237400175804734715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (288322894468655596157733975783544539086037438888186602749237400175804734715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (288322894468655596157733975783544539086037438888186602749237400175804734715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58223200514331645788274672243021549779381960549496770689437580031641729568 : Int) * 288322894468655596157733975783544539086037438888186602749237400175804734715 = (58223200514331645788274672243021549779381960549496770689437580031641729568 : Int) * 288322894468655596157733975783544539086037438888186602749237400175804734715 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH3)) = q11EdgeS004G027082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F01LogY ^ 2) 2 3 q11EdgeS004G027082F01LogH3 q11EdgeS004G027082F01LogH2 q11EdgeS004G027082F01LogH3_exact hBridge32
theorem q11EdgeS004G027082F01LogH1_exact : hsum (q11EdgeS004G027082F01LogY ^ 2) 1 5 = q11EdgeS004G027082F01LogH1 := by
  have hBridge1 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt2 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge6 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge8 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F01LogH1 = N3.frac (18814563075301993635010371962801720099822913902450012118590333631165220660038117832155327025467061) (55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F01LogH2 = N3.frac (58223200514331645788274672243021549779381960549496770689437580031641729568) (288322894468655596157733975783544539086037438888186602749237400175804734715) := rfl
  have hInt19 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (288322894468655596157733975783544539086037438888186602749237400175804734715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13030680032055776524225 : Int) * (58223200514331645788274672243021549779381960549496770689437580031641729568 : Int) * (55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 : Int) = (151737579268896198870582464565895876306640669038361211759890829674126899758788365474354090156960 : Int) * 970933588039883513411521 * 288322894468655596157733975783544539086037438888186602749237400175804734715 := rfl
  have hBridge23 : ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH2) = N3.frac (151737579268896198870582464565895876306640669038361211759890829674126899758788365474354090156960) (55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 + (151737579268896198870582464565895876306640669038361211759890829674126899758788365474354090156960 : Int) * 3) * (55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 : Int) = (18814563075301993635010371962801720099822913902450012118590333631165220660038117832155327025467061 : Int) * 3 * 55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH2)) = N3.frac (18814563075301993635010371962801720099822913902450012118590333631165220660038117832155327025467061) (55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18814563075301993635010371962801720099822913902450012118590333631165220660038117832155327025467061 : Int) * 55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 = (18814563075301993635010371962801720099822913902450012118590333631165220660038117832155327025467061 : Int) * 55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH2)) = q11EdgeS004G027082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F01LogY ^ 2) 1 4 q11EdgeS004G027082F01LogH2 q11EdgeS004G027082F01LogH1 q11EdgeS004G027082F01LogH2_exact hBridge32
theorem q11EdgeS004G027082F01LogH0_exact : hsum (q11EdgeS004G027082F01LogY ^ 2) 0 6 = q11EdgeS004G027082F01LogH0 := by
  have hBridge1 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt2 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge6 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge8 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F01LogH0 = N3.frac (54606258916854093945940829486388985185991335262342429527390267451207674276497917133949709891415147750173716419449489273588) (54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F01LogH1 = N3.frac (18814563075301993635010371962801720099822913902450012118590333631165220660038117832155327025467061) (55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303) := rfl
  have hInt19 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13030680032055776524225 : Int) * (18814563075301993635010371962801720099822913902450012118590333631165220660038117832155327025467061 : Int) * (54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 : Int) = (245166551377191611762673122195746972699924961864730010967363168823626791064262081539451633961872203328224712719806052725 : Int) * 970933588039883513411521 * 55988476488099292308419368494707472670548819700234952720491328404473281280837988400042918805930303 := rfl
  have hBridge23 : ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH1) = N3.frac (245166551377191611762673122195746972699924961864730010967363168823626791064262081539451633961872203328224712719806052725) (54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 + (245166551377191611762673122195746972699924961864730010967363168823626791064262081539451633961872203328224712719806052725 : Int) * 1) * (54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 : Int) = (54606258916854093945940829486388985185991335262342429527390267451207674276497917133949709891415147750173716419449489273588 : Int) * 1 * 54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH1)) = N3.frac (54606258916854093945940829486388985185991335262342429527390267451207674276497917133949709891415147750173716419449489273588) (54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54606258916854093945940829486388985185991335262342429527390267451207674276497917133949709891415147750173716419449489273588 : Int) * 54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 = (54606258916854093945940829486388985185991335262342429527390267451207674276497917133949709891415147750173716419449489273588 : Int) * 54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082F01LogY ^ 2) * q11EdgeS004G027082F01LogH1)) = q11EdgeS004G027082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F01LogY ^ 2) 0 5 q11EdgeS004G027082F01LogH1 q11EdgeS004G027082F01LogH0 q11EdgeS004G027082F01LogH1_exact hBridge32
theorem q11EdgeS004G027082F01LogP0_exact : (q11EdgeS004G027082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082F01LogP0 := by
  have hBridge1 : q11EdgeS004G027082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082F01LogP1_exact : (q11EdgeS004G027082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082F01LogP1 := by
  have hBridge1 : q11EdgeS004G027082F01LogP1 = N3.frac (13030680032055776524225) (970933588039883513411521) := rfl
  have hBridge2 : q11EdgeS004G027082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt4 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge8 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge10 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13030680032055776524225 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 1 * 970933588039883513411521 := rfl
  have hBridge15 : (q11EdgeS004G027082F01LogP0 * (q11EdgeS004G027082F01LogY ^ 2)) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13030680032055776524225 : Int) * 970933588039883513411521 = (13030680032055776524225 : Int) * 970933588039883513411521 := rfl
  have hBridge19 : (q11EdgeS004G027082F01LogP0 * (q11EdgeS004G027082F01LogY ^ 2)) = q11EdgeS004G027082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F01LogY ^ 2) 0 q11EdgeS004G027082F01LogP0 q11EdgeS004G027082F01LogP1 q11EdgeS004G027082F01LogP0_exact hBridge19
theorem q11EdgeS004G027082F01LogP2_exact : (q11EdgeS004G027082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082F01LogP2 := by
  have hBridge1 : q11EdgeS004G027082F01LogP2 = N3.frac (169798622097817133104949254571054622011850625) (942712032384002229558979104776742975475895533441) := rfl
  have hBridge2 : q11EdgeS004G027082F01LogP1 = N3.frac (13030680032055776524225) (970933588039883513411521) := rfl
  have hBridge3 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt4 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge8 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge10 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge9.trans hBridge8
  have hInt11 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (942712032384002229558979104776742975475895533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13030680032055776524225 : Int) * (13030680032055776524225 : Int) * (942712032384002229558979104776742975475895533441 : Int) = (169798622097817133104949254571054622011850625 : Int) * 970933588039883513411521 * 970933588039883513411521 := rfl
  have hBridge15 : (q11EdgeS004G027082F01LogP1 * (q11EdgeS004G027082F01LogY ^ 2)) = N3.frac (169798622097817133104949254571054622011850625) (942712032384002229558979104776742975475895533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942712032384002229558979104776742975475895533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (942712032384002229558979104776742975475895533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169798622097817133104949254571054622011850625 : Int) * 942712032384002229558979104776742975475895533441 = (169798622097817133104949254571054622011850625 : Int) * 942712032384002229558979104776742975475895533441 := rfl
  have hBridge19 : (q11EdgeS004G027082F01LogP1 * (q11EdgeS004G027082F01LogY ^ 2)) = q11EdgeS004G027082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F01LogY ^ 2) 1 q11EdgeS004G027082F01LogP1 q11EdgeS004G027082F01LogP2 q11EdgeS004G027082F01LogP1_exact hBridge19
theorem q11EdgeS004G027082F01LogP3_exact : (q11EdgeS004G027082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082F01LogP3 := by
  have hBridge1 : q11EdgeS004G027082F01LogP3 = N3.frac (2212591514440610444096958929556574439796107726662662204622393890625) (915310776090970146532488812011252505035039488533925723013452064050173761) := rfl
  have hBridge2 : q11EdgeS004G027082F01LogP2 = N3.frac (169798622097817133104949254571054622011850625) (942712032384002229558979104776742975475895533441) := rfl
  have hBridge3 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt4 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge8 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge10 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge9.trans hBridge8
  have hInt11 : (942712032384002229558979104776742975475895533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (915310776090970146532488812011252505035039488533925723013452064050173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169798622097817133104949254571054622011850625 : Int) * (13030680032055776524225 : Int) * (915310776090970146532488812011252505035039488533925723013452064050173761 : Int) = (2212591514440610444096958929556574439796107726662662204622393890625 : Int) * 942712032384002229558979104776742975475895533441 * 970933588039883513411521 := rfl
  have hBridge15 : (q11EdgeS004G027082F01LogP2 * (q11EdgeS004G027082F01LogY ^ 2)) = N3.frac (2212591514440610444096958929556574439796107726662662204622393890625) (915310776090970146532488812011252505035039488533925723013452064050173761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915310776090970146532488812011252505035039488533925723013452064050173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (915310776090970146532488812011252505035039488533925723013452064050173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2212591514440610444096958929556574439796107726662662204622393890625 : Int) * 915310776090970146532488812011252505035039488533925723013452064050173761 = (2212591514440610444096958929556574439796107726662662204622393890625 : Int) * 915310776090970146532488812011252505035039488533925723013452064050173761 := rfl
  have hBridge19 : (q11EdgeS004G027082F01LogP2 * (q11EdgeS004G027082F01LogY ^ 2)) = q11EdgeS004G027082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F01LogY ^ 2) 2 q11EdgeS004G027082F01LogP2 q11EdgeS004G027082F01LogP3 q11EdgeS004G027082F01LogP2_exact hBridge19
theorem q11EdgeS004G027082F01LogP4_exact : (q11EdgeS004G027082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082F01LogP4 := by
  have hBridge1 : q11EdgeS004G027082F01LogP4 = N3.frac (28831572066317312827990121141055911204955969447893369796411035827465092359817937312890625) (888705976001576068387609023725515439215060630162459566991925847690052083822825212699093949300481) := rfl
  have hBridge2 : q11EdgeS004G027082F01LogP3 = N3.frac (2212591514440610444096958929556574439796107726662662204622393890625) (915310776090970146532488812011252505035039488533925723013452064050173761) := rfl
  have hBridge3 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt4 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge8 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge10 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge9.trans hBridge8
  have hInt11 : (915310776090970146532488812011252505035039488533925723013452064050173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888705976001576068387609023725515439215060630162459566991925847690052083822825212699093949300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2212591514440610444096958929556574439796107726662662204622393890625 : Int) * (13030680032055776524225 : Int) * (888705976001576068387609023725515439215060630162459566991925847690052083822825212699093949300481 : Int) = (28831572066317312827990121141055911204955969447893369796411035827465092359817937312890625 : Int) * 915310776090970146532488812011252505035039488533925723013452064050173761 * 970933588039883513411521 := rfl
  have hBridge15 : (q11EdgeS004G027082F01LogP3 * (q11EdgeS004G027082F01LogY ^ 2)) = N3.frac (28831572066317312827990121141055911204955969447893369796411035827465092359817937312890625) (888705976001576068387609023725515439215060630162459566991925847690052083822825212699093949300481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888705976001576068387609023725515439215060630162459566991925847690052083822825212699093949300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888705976001576068387609023725515439215060630162459566991925847690052083822825212699093949300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28831572066317312827990121141055911204955969447893369796411035827465092359817937312890625 : Int) * 888705976001576068387609023725515439215060630162459566991925847690052083822825212699093949300481 = (28831572066317312827990121141055911204955969447893369796411035827465092359817937312890625 : Int) * 888705976001576068387609023725515439215060630162459566991925847690052083822825212699093949300481 := rfl
  have hBridge19 : (q11EdgeS004G027082F01LogP3 * (q11EdgeS004G027082F01LogY ^ 2)) = q11EdgeS004G027082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F01LogY ^ 2) 3 q11EdgeS004G027082F01LogP3 q11EdgeS004G027082F01LogP4 q11EdgeS004G027082F01LogP3_exact hBridge19
theorem q11EdgeS004G027082F01LogP5_exact : (q11EdgeS004G027082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082F01LogP5 := by
  have hBridge1 : q11EdgeS004G027082F01LogP5 = N3.frac (375694990417338112921390103151505611783869600197268873841253974237052379648003304542860850984621975350087890625) (862874481991696862447272323241162511322085877785360309784490544164826150562438969085877115197671040426118915979836241601) := rfl
  have hBridge2 : q11EdgeS004G027082F01LogP4 = N3.frac (28831572066317312827990121141055911204955969447893369796411035827465092359817937312890625) (888705976001576068387609023725515439215060630162459566991925847690052083822825212699093949300481) := rfl
  have hBridge3 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt4 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge8 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge10 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge9.trans hBridge8
  have hInt11 : (888705976001576068387609023725515439215060630162459566991925847690052083822825212699093949300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (862874481991696862447272323241162511322085877785360309784490544164826150562438969085877115197671040426118915979836241601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28831572066317312827990121141055911204955969447893369796411035827465092359817937312890625 : Int) * (13030680032055776524225 : Int) * (862874481991696862447272323241162511322085877785360309784490544164826150562438969085877115197671040426118915979836241601 : Int) = (375694990417338112921390103151505611783869600197268873841253974237052379648003304542860850984621975350087890625 : Int) * 888705976001576068387609023725515439215060630162459566991925847690052083822825212699093949300481 * 970933588039883513411521 := rfl
  have hBridge15 : (q11EdgeS004G027082F01LogP4 * (q11EdgeS004G027082F01LogY ^ 2)) = N3.frac (375694990417338112921390103151505611783869600197268873841253974237052379648003304542860850984621975350087890625) (862874481991696862447272323241162511322085877785360309784490544164826150562438969085877115197671040426118915979836241601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (862874481991696862447272323241162511322085877785360309784490544164826150562438969085877115197671040426118915979836241601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (862874481991696862447272323241162511322085877785360309784490544164826150562438969085877115197671040426118915979836241601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (375694990417338112921390103151505611783869600197268873841253974237052379648003304542860850984621975350087890625 : Int) * 862874481991696862447272323241162511322085877785360309784490544164826150562438969085877115197671040426118915979836241601 = (375694990417338112921390103151505611783869600197268873841253974237052379648003304542860850984621975350087890625 : Int) * 862874481991696862447272323241162511322085877785360309784490544164826150562438969085877115197671040426118915979836241601 := rfl
  have hBridge19 : (q11EdgeS004G027082F01LogP4 * (q11EdgeS004G027082F01LogY ^ 2)) = q11EdgeS004G027082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F01LogY ^ 2) 4 q11EdgeS004G027082F01LogP4 q11EdgeS004G027082F01LogP5 q11EdgeS004G027082F01LogP4_exact hBridge19
theorem q11EdgeS004G027082F01LogP6_exact : (q11EdgeS004G027082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082F01LogP6 := by
  have hBridge1 : q11EdgeS004G027082F01LogP6 = N3.frac (4895561209774594055371543004934120146817118700583261223517999332052046049115730327122702532368556044068534368522769030087324462890625) (837793816828254086839247655026817788458736525850222876567391842435110133621215337429522161826812697562202734840792361262318383290702814292885121) := rfl
  have hBridge2 : q11EdgeS004G027082F01LogP5 = N3.frac (375694990417338112921390103151505611783869600197268873841253974237052379648003304542860850984621975350087890625) (862874481991696862447272323241162511322085877785360309784490544164826150562438969085877115197671040426118915979836241601) := rfl
  have hBridge3 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hInt4 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge8 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge10 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge9.trans hBridge8
  have hInt11 : (862874481991696862447272323241162511322085877785360309784490544164826150562438969085877115197671040426118915979836241601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (837793816828254086839247655026817788458736525850222876567391842435110133621215337429522161826812697562202734840792361262318383290702814292885121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (375694990417338112921390103151505611783869600197268873841253974237052379648003304542860850984621975350087890625 : Int) * (13030680032055776524225 : Int) * (837793816828254086839247655026817788458736525850222876567391842435110133621215337429522161826812697562202734840792361262318383290702814292885121 : Int) = (4895561209774594055371543004934120146817118700583261223517999332052046049115730327122702532368556044068534368522769030087324462890625 : Int) * 862874481991696862447272323241162511322085877785360309784490544164826150562438969085877115197671040426118915979836241601 * 970933588039883513411521 := rfl
  have hBridge15 : (q11EdgeS004G027082F01LogP5 * (q11EdgeS004G027082F01LogY ^ 2)) = N3.frac (4895561209774594055371543004934120146817118700583261223517999332052046049115730327122702532368556044068534368522769030087324462890625) (837793816828254086839247655026817788458736525850222876567391842435110133621215337429522161826812697562202734840792361262318383290702814292885121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (837793816828254086839247655026817788458736525850222876567391842435110133621215337429522161826812697562202734840792361262318383290702814292885121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (837793816828254086839247655026817788458736525850222876567391842435110133621215337429522161826812697562202734840792361262318383290702814292885121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4895561209774594055371543004934120146817118700583261223517999332052046049115730327122702532368556044068534368522769030087324462890625 : Int) * 837793816828254086839247655026817788458736525850222876567391842435110133621215337429522161826812697562202734840792361262318383290702814292885121 = (4895561209774594055371543004934120146817118700583261223517999332052046049115730327122702532368556044068534368522769030087324462890625 : Int) * 837793816828254086839247655026817788458736525850222876567391842435110133621215337429522161826812697562202734840792361262318383290702814292885121 := rfl
  have hBridge19 : (q11EdgeS004G027082F01LogP5 * (q11EdgeS004G027082F01LogY ^ 2)) = q11EdgeS004G027082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F01LogY ^ 2) 5 q11EdgeS004G027082F01LogP5 q11EdgeS004G027082F01LogP6 q11EdgeS004G027082F01LogP5_exact hBridge19
def q11EdgeS004G027082F01LogPositive : QI := ⟨((2792592028921 : Rat) / 1099511627776), ((2792592028927 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082F01LogPositive_exact : logPos q11EdgeS004G027082F01LogArgument q11EdgeS004G027082F01LogK = q11EdgeS004G027082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082F01LogArgument q11EdgeS004G027082F01LogK q11EdgeS004G027082F01LogDown q11EdgeS004G027082F01LogUp q11EdgeS004G027082F01LogY q11EdgeS004G027082F01LogH0 q11EdgeS004G027082F01LogP6 q11EdgeS004G027082F01LogPositive
    q11EdgeS004G027082F01LogDown_exact q11EdgeS004G027082F01LogUp_exact q11EdgeS004G027082F01LogY_exact q11EdgeS004G027082F01LogH0_exact q11EdgeS004G027082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F01LogDown = N3.frac (435603809823) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G027082F01LogUp = N3.frac (871207619647) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082F01LogY = N3.frac (-114152004065) (985359623711) := rfl
  have hBridge7 : q11EdgeS004G027082F01LogH0 = N3.frac (54606258916854093945940829486388985185991335262342429527390267451207674276497917133949709891415147750173716419449489273588) (54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863) := rfl
  have hBridge8 : q11EdgeS004G027082F01LogP6 = N3.frac (4895561209774594055371543004934120146817118700583261223517999332052046049115730327122702532368556044068534368522769030087324462890625) (837793816828254086839247655026817788458736525850222876567391842435110133621215337429522161826812697562202734840792361262318383290702814292885121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435603809823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435603809822 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985359623711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985359623710 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114152004065 : Int) * 1 < (0 : Int) * 985359623711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114152004064 rfl
  have hBridge16 : q11EdgeS004G027082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G027082F01LogY) = N3.frac (114152004065) (985359623711) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114152004065) (985359623711))
  have hInt18 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114152004065 : Int) * (54606258916854093945940829486388985185991335262342429527390267451207674276497917133949709891415147750173716419449489273588 : Int) * (53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593 : Int) = (-6233413889851171029128929457779747299122507683921690856832629838931695623169986170638660433030392654580405681169155344620791273135220 : Int) * 985359623711 * 54361092365476902334178156364193238213291410300477699516422904282384047485433655052410258257453275546845491706729683220863 := rfl
  have hBridge22 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogH0) = N3.frac (-6233413889851171029128929457779747299122507683921690856832629838931695623169986170638660433030392654580405681169155344620791273135220) (53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6233413889851171029128929457779747299122507683921690856832629838931695623169986170638660433030392654580405681169155344620791273135220 : Int) * (53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593 : Int) = (-12466827779702342058257858915559494598245015367843381713665259677863391246339972341277320866060785309160811362338310689241582546270440 : Int) * 1 * 53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogH0)) = N3.frac (-12466827779702342058257858915559494598245015367843381713665259677863391246339972341277320866060785309160811362338310689241582546270440) (53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (837793816828254086839247655026817788458736525850222876567391842435110133621215337429522161826812697562202734840792361262318383290702814292885121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (825528200097290906521018986703564313649461821762267037999929225194551123199843674696055851360203408020368933819018270586521215122804795016365995373110704031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114152004065 : Int) * (4895561209774594055371543004934120146817118700583261223517999332052046049115730327122702532368556044068534368522769030087324462890625 : Int) * (825528200097290906521018986703564313649461821762267037999929225194551123199843674696055851360203408020368933819018270586521215122804795016365995373110704031 : Int) = (558838123118645778342497212184561998056666130720567953057983533353072445390226037957154519228721203620691654374203338367584369392864566650390625 : Int) * 985359623711 * 837793816828254086839247655026817788458736525850222876567391842435110133621215337429522161826812697562202734840792361262318383290702814292885121 := rfl
  have hBridge32 : ((-q11EdgeS004G027082F01LogY) * q11EdgeS004G027082F01LogP6) = N3.frac (558838123118645778342497212184561998056666130720567953057983533353072445390226037957154519228721203620691654374203338367584369392864566650390625) (825528200097290906521018986703564313649461821762267037999929225194551123199843674696055851360203408020368933819018270586521215122804795016365995373110704031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985359623711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114152004065 : Int) * (-114152004065 : Int) * (970933588039883513411521 : Int) = (13030680032055776524225 : Int) * 985359623711 * 985359623711 := rfl
  have hBridge37 : (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) = N3.frac (13030680032055776524225) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G027082F01LogY ^ 2) = (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogY) := pow_two q11EdgeS004G027082F01LogY
  have hBridge39 : (q11EdgeS004G027082F01LogY ^ 2) = N3.frac (13030680032055776524225) (970933588039883513411521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 970933588039883513411521 - (13030680032055776524225 : Int) * 1) * (970933588039883513411521 : Int) = (957902908007827736887296 : Int) * 1 * 970933588039883513411521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G027082F01LogY ^ 2)) = N3.frac (957902908007827736887296) (970933588039883513411521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (825528200097290906521018986703564313649461821762267037999929225194551123199843674696055851360203408020368933819018270586521215122804795016365995373110704031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (970933588039883513411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (814448972881943160554157700611916280776978995787559028845320404400999570696633059557433781007621173045097180902786180166471382322650170509869608274342445056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (957902908007827736887296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (558838123118645778342497212184561998056666130720567953057983533353072445390226037957154519228721203620691654374203338367584369392864566650390625 : Int) * 970933588039883513411521 * (814448972881943160554157700611916280776978995787559028845320404400999570696633059557433781007621173045097180902786180166471382322650170509869608274342445056 : Int) = (558838123118645778342497212184561998056666130720567953057983533353072445390226037957154519228721203620691654374203338367584369392864566650390625 : Int) * 825528200097290906521018986703564313649461821762267037999929225194551123199843674696055851360203408020368933819018270586521215122804795016365995373110704031 * (957902908007827736887296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G027082F01LogY) * q11EdgeS004G027082F01LogP6) / ((1 : Rat) - (q11EdgeS004G027082F01LogY ^ 2))) = N3.frac (558838123118645778342497212184561998056666130720567953057983533353072445390226037957154519228721203620691654374203338367584369392864566650390625) (814448972881943160554157700611916280776978995787559028845320404400999570696633059557433781007621173045097180902786180166471382322650170509869608274342445056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (814448972881943160554157700611916280776978995787559028845320404400999570696633059557433781007621173045097180902786180166471382322650170509869608274342445056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (407224486440971580277078850305958140388489497893779514422660202200499785348316529778716890503810586522548590451393090083235691161325085254934804137171222528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (558838123118645778342497212184561998056666130720567953057983533353072445390226037957154519228721203620691654374203338367584369392864566650390625 : Int) * (407224486440971580277078850305958140388489497893779514422660202200499785348316529778716890503810586522548590451393090083235691161325085254934804137171222528 : Int) = (558838123118645778342497212184561998056666130720567953057983533353072445390226037957154519228721203620691654374203338367584369392864566650390625 : Int) * 1 * 814448972881943160554157700611916280776978995787559028845320404400999570696633059557433781007621173045097180902786180166471382322650170509869608274342445056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G027082F01LogY) * q11EdgeS004G027082F01LogP6) / ((1 : Rat) - (q11EdgeS004G027082F01LogY ^ 2)))) = N3.frac (558838123118645778342497212184561998056666130720567953057983533353072445390226037957154519228721203620691654374203338367584369392864566650390625) (407224486440971580277078850305958140388489497893779514422660202200499785348316529778716890503810586522548590451393090083235691161325085254934804137171222528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G027082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G027082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G027082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G027082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871207619647 : Int) * 549755813888 - (435603809823 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G027082F01LogUp - q11EdgeS004G027082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871207619646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435603809823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (871207619646 : Int) = (1 : Int) * 1099511627776 * (435603809823 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G027082F01LogUp - q11EdgeS004G027082F01LogDown) / q11EdgeS004G027082F01LogDown) = N3.frac (1) (871207619646) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (407224486440971580277078850305958140388489497893779514422660202200499785348316529778716890503810586522548590451393090083235691161325085254934804137171222528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12466827779702342058257858915559494598245015367843381713665259677863391246339972341277320866060785309160811362338310689241582546270440 : Int) * 407224486440971580277078850305958140388489497893779514422660202200499785348316529778716890503810586522548590451393090083235691161325085254934804137171222528 - (558838123118645778342497212184561998056666130720567953057983533353072445390226037957154519228721203620691654374203338367584369392864566650390625 : Int) * 53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593) * (1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584 : Int) = (-284333585330477559123990484546948319282015664987280245885823742459846478403604307436638534330442835497248952328680390763106708893988322159493641697556322595 : Int) * 53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593 * 407224486440971580277078850305958140388489497893779514422660202200499785348316529778716890503810586522548590451393090083235691161325085254934804137171222528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082F01LogY) * q11EdgeS004G027082F01LogP6) / ((1 : Rat) - (q11EdgeS004G027082F01LogY ^ 2))))) = N3.frac (-284333585330477559123990484546948319282015664987280245885823742459846478403604307436638534330442835497248952328680390763106708893988322159493641697556322595) (1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G027082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (582539300595719690719240451296746454794630286064786216386785796452283552191233439128947578197208289893935094525422701954701935522067668802644926267392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-284333585330477559123990484546948319282015664987280245885823742459846478403604307436638534330442835497248952328680390763106708893988322159493641697556322595 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584) * (582539300595719690719240451296746454794630286064786216386785796452283552191233439128947578197208289893935094525422701954701935522067668802644926267392000000000000000000000 : Int) = (1479561076282451620852873054347936823056987670216933437099866535481404277659804523407109877761158989745407927007084286270967909172120348546748336926658129224412744233412481 : Int) * 1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082F01LogY) * q11EdgeS004G027082F01LogP6) / ((1 : Rat) - (q11EdgeS004G027082F01LogY ^ 2))))) + ((q11EdgeS004G027082F01LogK : Rat) * L2.lo)) = N3.frac (1479561076282451620852873054347936823056987670216933437099866535481404277659804523407109877761158989745407927007084286270967909172120348546748336926658129224412744233412481) (582539300595719690719240451296746454794630286064786216386785796452283552191233439128947578197208289893935094525422701954701935522067668802644926267392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (407224486440971580277078850305958140388489497893779514422660202200499785348316529778716890503810586522548590451393090083235691161325085254934804137171222528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12466827779702342058257858915559494598245015367843381713665259677863391246339972341277320866060785309160811362338310689241582546270440 : Int) * 407224486440971580277078850305958140388489497893779514422660202200499785348316529778716890503810586522548590451393090083235691161325085254934804137171222528 + (558838123118645778342497212184561998056666130720567953057983533353072445390226037957154519228721203620691654374203338367584369392864566650390625 : Int) * 53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593) * (1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584 : Int) = (-284333585327124530385278609876893336008908292998940249101500334741498577203485872764297178102699908381876625106956240836861488863782815943136454297653978845 : Int) * 53565225517765235371067685729457169079939410012467215439049399628431715516236062096098346060160490154004071461199931824903796184682593 * 407224486440971580277078850305958140388489497893779514422660202200499785348316529778716890503810586522548590451393090083235691161325085254934804137171222528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F01LogY) * q11EdgeS004G027082F01LogP6) / ((1 : Rat) - (q11EdgeS004G027082F01LogY ^ 2))))) = N3.frac (-284333585327124530385278609876893336008908292998940249101500334741498577203485872764297178102699908381876625106956240836861488863782815943136454297653978845) (1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871207619646 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-284333585327124530385278609876893336008908292998940249101500334741498577203485872764297178102699908381876625106956240836861488863782815943136454297653978845 : Int) * 871207619646 + (1 : Int) * 1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584) * (1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584 : Int) = (-284333585325722254473344643535258421663397134476846033935541741872421832348735099309599062179081972500562615179503120895517789724092811201288309151289157341 : Int) * 1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584 * 871207619646 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F01LogY) * q11EdgeS004G027082F01LogP6) / ((1 : Rat) - (q11EdgeS004G027082F01LogY ^ 2))))) + ((q11EdgeS004G027082F01LogUp - q11EdgeS004G027082F01LogDown) / q11EdgeS004G027082F01LogDown)) = N3.frac (-284333585325722254473344643535258421663397134476846033935541741872421832348735099309599062179081972500562615179503120895517789724092811201288309151289157341) (1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G027082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (582539300595719690719240451296746454794630286064786216386785796452283552191233439128947578197208289893935094525422701954701935522067668802644926267392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-284333585325722254473344643535258421663397134476846033935541741872421832348735099309599062179081972500562615179503120895517789724092811201288309151289157341 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584) * (582539300595719690719240451296746454794630286064786216386785796452283552191233439128947578197208289893935094525422701954701935522067668802644926267392000000000000000000000 : Int) = (1479561076284719126811207278500016193833137170450634050901319112386726352658632043087822324725203876026436169039718543065830419021340733163220657883938796661517550012700799 : Int) * 1221673459322914740831236550917874421165468493681338543267980606601499356044949589336150671511431759567645771354179270249707073483975255764804412411513667584 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F01LogY) * q11EdgeS004G027082F01LogP6) / ((1 : Rat) - (q11EdgeS004G027082F01LogY ^ 2))))) + ((q11EdgeS004G027082F01LogUp - q11EdgeS004G027082F01LogDown) / q11EdgeS004G027082F01LogDown)) + ((q11EdgeS004G027082F01LogK : Rat) * L2.hi)) = N3.frac (1479561076284719126811207278500016193833137170450634050901319112386726352658632043087822324725203876026436169039718543065830419021340733163220657883938796661517550012700799) (582539300595719690719240451296746454794630286064786216386785796452283552191233439128947578197208289893935094525422701954701935522067668802644926267392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (582539300595719690719240451296746454794630286064786216386785796452283552191233439128947578197208289893935094525422701954701935522067668802644926267392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2792592028921 : Int) * 582539300595719690719240451296746454794630286064786216386785796452283552191233439128947578197208289893935094525422701954701935522067668802644926267392000000000000000000000 ≤ (1479561076282451620852873054347936823056987670216933437099866535481404277659804523407109877761158989745407927007084286270967909172120348546748336926658129224412744233412481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507733314077731733552062945548202753646385593027678091001028330747558330671006887669101630364216131256932614588144069520692397372890589848096148152980809758514271544672256 rfl
  have hInt115 : (1479561076282451620852873054347936823056987670216933437099866535481404277659804523407109877761158989745407927007084286270967909172120348546748336926658129224412744233412481 : Int) * 1099511627776 < ((2792592028921 : Int)+1) * 582539300595719690719240451296746454794630286064786216386785796452283552191233439128947578197208289893935094525422701954701935522067668802644926267392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74805986517987957167177505748543701148244693037108125385757465704725221520226551459845947832992158637002479937278632434009538149177078954548778114411190241485728455327743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082F01LogY) * q11EdgeS004G027082F01LogP6) / ((1 : Rat) - (q11EdgeS004G027082F01LogY ^ 2))))) + ((q11EdgeS004G027082F01LogK : Rat) * L2.lo))) = N3.frac (2792592028921) 1099511627776 := root129_rdn_cert (2792592028921 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (582539300595719690719240451296746454794630286064786216386785796452283552191233439128947578197208289893935094525422701954701935522067668802644926267392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2792592028927 : Int)-1) * 582539300595719690719240451296746454794630286064786216386785796452283552191233439128947578197208289893935094525422701954701935522067668802644926267392000000000000000000000 < (1479561076284719126811207278500016193833137170450634050901319112386726352658632043087822324725203876026436169039718543065830419021340733163220657883938796661517550012700799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88185978338974910858703026298451999158288455789201115507598667992940025319658044845425999360348066116651743740297278180320133980823324423256729082843912856144982545793023 rfl
  have hInt119 : (1479561076284719126811207278500016193833137170450634050901319112386726352658632043087822324725203876026436169039718543065830419021340733163220657883938796661517550012700799 : Int) * 1099511627776 ≤ (2792592028927 : Int) * 582539300595719690719240451296746454794630286064786216386785796452283552191233439128947578197208289893935094525422701954701935522067668802644926267392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 494353322256744779860537424998294455636341830275585100879187128459343526871575394283521578836860223777283350785125423774381801541244344379388197184548087143855017454206976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F01LogY) * q11EdgeS004G027082F01LogP6) / ((1 : Rat) - (q11EdgeS004G027082F01LogY ^ 2))))) + ((q11EdgeS004G027082F01LogUp - q11EdgeS004G027082F01LogDown) / q11EdgeS004G027082F01LogDown)) + ((q11EdgeS004G027082F01LogK : Rat) * L2.hi))) = N3.frac (2792592028927) 1099511627776 := root129_rup_cert (2792592028927 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G027082F01LogPositive.lo = N3.frac (2792592028921) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G027082F01LogPositive.hi = N3.frac (2792592028927) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2792592028921 : Int) * 1099511627776 = (2792592028921 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082F01LogY) * q11EdgeS004G027082F01LogP6) / ((1 : Rat) - (q11EdgeS004G027082F01LogY ^ 2))))) + ((q11EdgeS004G027082F01LogK : Rat) * L2.lo))) = q11EdgeS004G027082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2792592028927 : Int) * 1099511627776 = (2792592028927 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G027082F01LogY * q11EdgeS004G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F01LogY) * q11EdgeS004G027082F01LogP6) / ((1 : Rat) - (q11EdgeS004G027082F01LogY ^ 2))))) + ((q11EdgeS004G027082F01LogUp - q11EdgeS004G027082F01LogDown) / q11EdgeS004G027082F01LogDown)) + ((q11EdgeS004G027082F01LogK : Rat) * L2.hi))) = q11EdgeS004G027082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G027082F01LogValue : QI := ⟨((2792592028921 : Rat) / 1099511627776), ((2792592028927 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082F01LogValue_exact : logI q11EdgeS004G027082F01LogArgument = q11EdgeS004G027082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082F01LogArgument q11EdgeS004G027082F01LogK q11EdgeS004G027082F01LogPositive q11EdgeS004G027082F01LogValue q11EdgeS004G027082F01LogK_exact q11EdgeS004G027082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F01LogArgument = N3.frac (469166724113444819619646710693991378304570201) (37007127871676469940066328070505530025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt7 : (0 : Int) * 37007127871676469940066328070505530025000000 < (469166724113444819619646710693991378304570201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469166724113444819619646710693991378304570200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082F01LogPositive.lo = N3.frac (2792592028921) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G027082F01LogPositive.hi = N3.frac (2792592028927) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G027082F01LogValue.lo = N3.frac (2792592028921) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G027082F01LogValue.hi = N3.frac (2792592028927) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2792592028921 : Int) * 1099511627776 = (2792592028921 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G027082F01LogPositive.lo = q11EdgeS004G027082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2792592028927 : Int) * 1099511627776 = (2792592028927 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G027082F01LogPositive.hi = q11EdgeS004G027082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082F01AtanMagnitude : Rat := ((20994303683177524280101 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082F01AtanReduced : Rat := ((5329722035150000000000 : Rat) / 20994303683177524280101)
def q11EdgeS004G027082F01AtanRatio : Rat := ((324584457422475719899 : Rat) / 89306936767860097120404)
def q11EdgeS004G027082F01AtanDown : Rat := ((999038815 : Rat) / 274877906944)
def q11EdgeS004G027082F01AtanUp : Rat := ((3996155261 : Rat) / 1099511627776)
def q11EdgeS004G027082F01AtanIndex : Nat := 1
theorem q11EdgeS004G027082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082F01AtanArgument = q11EdgeS004G027082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082F01AtanArgument = N3.frac (20994303683177524280101) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (0 : Int) * 5329722035150000000000 ≤ (20994303683177524280101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20994303683177524280101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082F01AtanMagnitude = N3.frac (20994303683177524280101) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20994303683177524280101 : Int) * 5329722035150000000000 = (20994303683177524280101 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082F01AtanArgument = q11EdgeS004G027082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082F01AtanMagnitude = q11EdgeS004G027082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G027082F01AtanMagnitude = N3.frac (20994303683177524280101) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (1 : Int) * 5329722035150000000000 < (20994303683177524280101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15664581648027524280100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20994303683177524280101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20994303683177524280101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5329722035150000000000 * (20994303683177524280101 : Int) = (5329722035150000000000 : Int) * 1 * (20994303683177524280101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082F01AtanMagnitude) = N3.frac (5329722035150000000000) (20994303683177524280101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082F01AtanReduced = N3.frac (5329722035150000000000) (20994303683177524280101) := rfl
  have hInt14 : (20994303683177524280101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20994303683177524280101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5329722035150000000000 : Int) * 20994303683177524280101 = (5329722035150000000000 : Int) * 20994303683177524280101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082F01AtanMagnitude) = q11EdgeS004G027082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082F01AtanIndex_exact : atIdx q11EdgeS004G027082F01AtanReduced = q11EdgeS004G027082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G027082F01AtanReduced = N3.frac (5329722035150000000000) (20994303683177524280101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (20994303683177524280101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20994303683177524280100 rfl
  have hInt12 : (1 : Int) * 20994303683177524280101 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21643472598022475719899 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (20994303683177524280101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20994303683177524280100 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5329722035150000000000 : Int) * 8 < (3 : Int) * 20994303683177524280101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20345134768332572840302 rfl
  have hBridge25 : q11EdgeS004G027082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G027082F01AtanIndex]
theorem q11EdgeS004G027082F01AtanRatio_exact : (q11EdgeS004G027082F01AtanReduced - (q11EdgeS004G027082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082F01AtanReduced * ((q11EdgeS004G027082F01AtanIndex : Rat) / 4)) = q11EdgeS004G027082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G027082F01AtanReduced = N3.frac (5329722035150000000000) (20994303683177524280101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G027082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G027082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G027082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20994303683177524280101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83977214732710097120404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5329722035150000000000 : Int) * 4 - (1 : Int) * 20994303683177524280101) * (83977214732710097120404 : Int) = (324584457422475719899 : Int) * 20994303683177524280101 * 4 := rfl
  have hBridge16 : (q11EdgeS004G027082F01AtanReduced - ((q11EdgeS004G027082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (324584457422475719899) (83977214732710097120404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20994303683177524280101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20994303683177524280101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5329722035150000000000 : Int) * (1 : Int) * (20994303683177524280101 : Int) = (1332430508787500000000 : Int) * 20994303683177524280101 * 4 := rfl
  have hBridge22 : (q11EdgeS004G027082F01AtanReduced * ((q11EdgeS004G027082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1332430508787500000000) (20994303683177524280101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20994303683177524280101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20994303683177524280101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 20994303683177524280101 + (1332430508787500000000 : Int) * 1) * (20994303683177524280101 : Int) = (22326734191965024280101 : Int) * 1 * 20994303683177524280101 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082F01AtanReduced * ((q11EdgeS004G027082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (22326734191965024280101) (20994303683177524280101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (83977214732710097120404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20994303683177524280101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89306936767860097120404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22326734191965024280101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (324584457422475719899 : Int) * 20994303683177524280101 * (89306936767860097120404 : Int) = (324584457422475719899 : Int) * 83977214732710097120404 * (22326734191965024280101 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082F01AtanReduced - ((q11EdgeS004G027082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082F01AtanReduced * ((q11EdgeS004G027082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (324584457422475719899) (89306936767860097120404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082F01AtanRatio = N3.frac (324584457422475719899) (89306936767860097120404) := rfl
  have hInt35 : (89306936767860097120404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (89306936767860097120404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (324584457422475719899 : Int) * 89306936767860097120404 = (324584457422475719899 : Int) * 89306936767860097120404 := rfl
  have hBridge38 : ((q11EdgeS004G027082F01AtanReduced - ((q11EdgeS004G027082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082F01AtanReduced * ((q11EdgeS004G027082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082F01AtanDown_exact : rdn q11EdgeS004G027082F01AtanRatio = q11EdgeS004G027082F01AtanDown := by
  have hBridge1 : q11EdgeS004G027082F01AtanRatio = N3.frac (324584457422475719899) (89306936767860097120404) := rfl
  have hInt2 : 0 < (89306936767860097120404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3996155260 : Int) * 89306936767860097120404 ≤ (324584457422475719899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12004518062173626389584 rfl
  have hInt4 : (324584457422475719899 : Int) * 1099511627776 < ((3996155260 : Int)+1) * 89306936767860097120404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77302418705686470730819 rfl
  have hBridge5 : (rdn q11EdgeS004G027082F01AtanRatio) = N3.frac (3996155260) 1099511627776 := root129_rdn_cert (3996155260 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3996155260 : Int) * 274877906944 = (999038815 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082F01AtanRatio) = q11EdgeS004G027082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082F01AtanUp_exact : rup q11EdgeS004G027082F01AtanRatio = q11EdgeS004G027082F01AtanUp := by
  have hBridge1 : q11EdgeS004G027082F01AtanRatio = N3.frac (324584457422475719899) (89306936767860097120404) := rfl
  have hInt2 : 0 < (89306936767860097120404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3996155261 : Int)-1) * 89306936767860097120404 < (324584457422475719899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12004518062173626389583 rfl
  have hInt4 : (324584457422475719899 : Int) * 1099511627776 ≤ (3996155261 : Int) * 89306936767860097120404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77302418705686470730820 rfl
  have hBridge5 : (rup q11EdgeS004G027082F01AtanRatio) = N3.frac (3996155261) 1099511627776 := root129_rup_cert (3996155261 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082F01AtanUp = N3.frac (3996155261) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3996155261 : Int) * 1099511627776 = (3996155261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082F01AtanRatio) = q11EdgeS004G027082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082F01AtanH0 : Rat := ((1706591879022270468817935446060686345129991134515816701556964661040996905053658384825070942936397164468869576104724993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS004G027082F01AtanH1 : Rat := ((7528825297593849644939345621986551477480723202773453674432666811416519947648631809202555669311 : Rat) / (693 * 2 ^ 304))
def q11EdgeS004G027082F01AtanH2 : Rat := ((298929068153824020732421034269535049713022804397960813295670482208288133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G027082F01AtanH3 : Rat := ((565184279597699402691081040636348833688816633279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G027082F01AtanH4 : Rat := ((831127518278072668172471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G027082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082F01AtanP1 : Rat := ((998078553876604225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G027082F01AtanP2 : Rat := ((996160799708413562651807817287850625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G027082F01AtanP3 : Rat := ((994246730401534996340865286180623272802703524043890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G027082F01AtanP4 : Rat := ((992336338875706042689172643876849422778815061837904564089529232312890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G027082F01AtanP5 : Rat := ((990429618064268561220041328047149283462831559670501831579316504665715321553752068837890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G027082F01AtanP6 : Rat := ((988526560914142614346164905597656455454311813447908400517035435138442167448496840107730894718051386962890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G027082F01AtanH6_exact : hsum (-q11EdgeS004G027082F01AtanDown ^ 2) 6 0 = q11EdgeS004G027082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge8 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (-998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082F01AtanH5_exact : hsum (-q11EdgeS004G027082F01AtanDown ^ 2) 5 1 = q11EdgeS004G027082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge8 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (-998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-998078553876604225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH6)) = q11EdgeS004G027082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F01AtanDown ^ 2) 5 0 q11EdgeS004G027082F01AtanH6 q11EdgeS004G027082F01AtanH5 q11EdgeS004G027082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_407b4f44eeaff234 : q11EdgeS004G027082F01AtanH4 = N3.frac (831127518278072668172471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanH4_exact : hsum (-q11EdgeS004G027082F01AtanDown ^ 2) 4 2 = q11EdgeS004G027082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge8 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (-998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F01AtanH4 = N3.frac (831127518278072668172471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_407b4f44eeaff234
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-998078553876604225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-998078553876604225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH5) = N3.frac (-998078553876604225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-998078553876604225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831127518278072668172471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH5)) = N3.frac (831127518278072668172471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831127518278072668172471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831127518278072668172471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH5)) = q11EdgeS004G027082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F01AtanDown ^ 2) 4 1 q11EdgeS004G027082F01AtanH5 q11EdgeS004G027082F01AtanH4 q11EdgeS004G027082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d9244adb6cdcd244 : q11EdgeS004G027082F01AtanH3 = N3.frac (565184279597699402691081040636348833688816633279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanH3_exact : hsum (-q11EdgeS004G027082F01AtanDown ^ 2) 3 3 = q11EdgeS004G027082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge8 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (-998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F01AtanH3 = N3.frac (565184279597699402691081040636348833688816633279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d9244adb6cdcd244
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F01AtanH4 = N3.frac (831127518278072668172471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_407b4f44eeaff234
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-998078553876604225 : Int) * (831127518278072668172471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-829530551530029714314752235891474107289975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH4) = N3.frac (-829530551530029714314752235891474107289975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-829530551530029714314752235891474107289975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565184279597699402691081040636348833688816633279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH4)) = N3.frac (565184279597699402691081040636348833688816633279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565184279597699402691081040636348833688816633279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565184279597699402691081040636348833688816633279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH4)) = q11EdgeS004G027082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F01AtanDown ^ 2) 3 2 q11EdgeS004G027082F01AtanH4 q11EdgeS004G027082F01AtanH3 q11EdgeS004G027082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a61b9a7057418559 : q11EdgeS004G027082F01AtanH2 = N3.frac (298929068153824020732421034269535049713022804397960813295670482208288133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanH2_exact : hsum (-q11EdgeS004G027082F01AtanDown ^ 2) 2 4 = q11EdgeS004G027082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge8 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (-998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F01AtanH2 = N3.frac (298929068153824020732421034269535049713022804397960813295670482208288133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a61b9a7057418559
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F01AtanH3 = N3.frac (565184279597699402691081040636348833688816633279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d9244adb6cdcd244
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-998078553876604225 : Int) * (565184279597699402691081040636348833688816633279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-564098308454662169365803067723039253170591833810874961269647003775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH3) = N3.frac (-564098308454662169365803067723039253170591833810874961269647003775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-564098308454662169365803067723039253170591833810874961269647003775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298929068153824020732421034269535049713022804397960813295670482208288133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH3)) = N3.frac (298929068153824020732421034269535049713022804397960813295670482208288133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298929068153824020732421034269535049713022804397960813295670482208288133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298929068153824020732421034269535049713022804397960813295670482208288133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH3)) = q11EdgeS004G027082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F01AtanDown ^ 2) 2 3 q11EdgeS004G027082F01AtanH3 q11EdgeS004G027082F01AtanH2 q11EdgeS004G027082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64cf99bb8df22b7d : q11EdgeS004G027082F01AtanH1 = N3.frac (7528825297593849644939345621986551477480723202773453674432666811416519947648631809202555669311) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanH1_exact : hsum (-q11EdgeS004G027082F01AtanDown ^ 2) 1 5 = q11EdgeS004G027082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge8 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (-998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F01AtanH1 = N3.frac (7528825297593849644939345621986551477480723202773453674432666811416519947648631809202555669311) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_64cf99bb8df22b7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F01AtanH2 = N3.frac (298929068153824020732421034269535049713022804397960813295670482208288133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a61b9a7057418559
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-998078553876604225 : Int) * (298929068153824020732421034269535049713022804397960813295670482208288133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-59670938410929908829642374510205765503980215846707918508289397273336276660656851281032385 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH2) = N3.frac (-59670938410929908829642374510205765503980215846707918508289397273336276660656851281032385) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-59670938410929908829642374510205765503980215846707918508289397273336276660656851281032385 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7528825297593849644939345621986551477480723202773453674432666811416519947648631809202555669311 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH2)) = N3.frac (7528825297593849644939345621986551477480723202773453674432666811416519947648631809202555669311) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7528825297593849644939345621986551477480723202773453674432666811416519947648631809202555669311 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7528825297593849644939345621986551477480723202773453674432666811416519947648631809202555669311 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH2)) = q11EdgeS004G027082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F01AtanDown ^ 2) 1 4 q11EdgeS004G027082F01AtanH2 q11EdgeS004G027082F01AtanH1 q11EdgeS004G027082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c541d8f5875afd09 : q11EdgeS004G027082F01AtanH0 = N3.frac (1706591879022270468817935446060686345129991134515816701556964661040996905053658384825070942936397164468869576104724993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanH0_exact : hsum (-q11EdgeS004G027082F01AtanDown ^ 2) 0 6 = q11EdgeS004G027082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge8 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (-998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F01AtanH0 = N3.frac (1706591879022270468817935446060686345129991134515816701556964661040996905053658384825070942936397164468869576104724993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c541d8f5875afd09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F01AtanH1 = N3.frac (7528825297593849644939345621986551477480723202773453674432666811416519947648631809202555669311) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_64cf99bb8df22b7d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-998078553876604225 : Int) * (7528825297593849644939345621986551477480723202773453674432666811416519947648631809202555669311 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-7514359065412063900478276783927802525072636217957248545797030395919174314549781809464228305744223567498725438975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH1) = N3.frac (-7514359065412063900478276783927802525072636217957248545797030395919174314549781809464228305744223567498725438975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-7514359065412063900478276783927802525072636217957248545797030395919174314549781809464228305744223567498725438975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706591879022270468817935446060686345129991134515816701556964661040996905053658384825070942936397164468869576104724993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH1)) = N3.frac (1706591879022270468817935446060686345129991134515816701556964661040996905053658384825070942936397164468869576104724993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706591879022270468817935446060686345129991134515816701556964661040996905053658384825070942936397164468869576104724993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706591879022270468817935446060686345129991134515816701556964661040996905053658384825070942936397164468869576104724993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082F01AtanDown ^ 2)) * q11EdgeS004G027082F01AtanH1)) = q11EdgeS004G027082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F01AtanDown ^ 2) 0 5 q11EdgeS004G027082F01AtanH1 q11EdgeS004G027082F01AtanH0 q11EdgeS004G027082F01AtanH1_exact hBridge33
theorem q11EdgeS004G027082F01AtanP0_exact : (q11EdgeS004G027082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G027082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b517c9e544faa4d7 : q11EdgeS004G027082F01AtanP1 = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanP1_exact : (q11EdgeS004G027082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G027082F01AtanP1 = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b517c9e544faa4d7
  have hBridge2 : q11EdgeS004G027082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge10 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (998078553876604225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F01AtanP0 * (q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (998078553876604225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (998078553876604225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F01AtanP0 * (q11EdgeS004G027082F01AtanDown ^ 2)) = q11EdgeS004G027082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F01AtanDown ^ 2) 0 q11EdgeS004G027082F01AtanP0 q11EdgeS004G027082F01AtanP1 q11EdgeS004G027082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb993303dc4cab88 : q11EdgeS004G027082F01AtanP2 = N3.frac (996160799708413562651807817287850625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanP2_exact : (q11EdgeS004G027082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G027082F01AtanP2 = N3.frac (996160799708413562651807817287850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bb993303dc4cab88
  have hBridge2 : q11EdgeS004G027082F01AtanP1 = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b517c9e544faa4d7
  have hBridge3 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge10 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (998078553876604225 : Int) * (998078553876604225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (996160799708413562651807817287850625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F01AtanP1 * (q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (996160799708413562651807817287850625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (996160799708413562651807817287850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (996160799708413562651807817287850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F01AtanP1 * (q11EdgeS004G027082F01AtanDown ^ 2)) = q11EdgeS004G027082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F01AtanDown ^ 2) 1 q11EdgeS004G027082F01AtanP1 q11EdgeS004G027082F01AtanP2 q11EdgeS004G027082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_27a01762a6ef7d18 : q11EdgeS004G027082F01AtanP3 = N3.frac (994246730401534996340865286180623272802703524043890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanP3_exact : (q11EdgeS004G027082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G027082F01AtanP3 = N3.frac (994246730401534996340865286180623272802703524043890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_27a01762a6ef7d18
  have hBridge2 : q11EdgeS004G027082F01AtanP2 = N3.frac (996160799708413562651807817287850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bb993303dc4cab88
  have hBridge3 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge10 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (996160799708413562651807817287850625 : Int) * (998078553876604225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (994246730401534996340865286180623272802703524043890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F01AtanP2 * (q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (994246730401534996340865286180623272802703524043890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (994246730401534996340865286180623272802703524043890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (994246730401534996340865286180623272802703524043890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F01AtanP2 * (q11EdgeS004G027082F01AtanDown ^ 2)) = q11EdgeS004G027082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F01AtanDown ^ 2) 2 q11EdgeS004G027082F01AtanP2 q11EdgeS004G027082F01AtanP3 q11EdgeS004G027082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9cdd970fe5068bab : q11EdgeS004G027082F01AtanP4 = N3.frac (992336338875706042689172643876849422778815061837904564089529232312890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanP4_exact : (q11EdgeS004G027082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G027082F01AtanP4 = N3.frac (992336338875706042689172643876849422778815061837904564089529232312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9cdd970fe5068bab
  have hBridge2 : q11EdgeS004G027082F01AtanP3 = N3.frac (994246730401534996340865286180623272802703524043890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_27a01762a6ef7d18
  have hBridge3 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge10 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (994246730401534996340865286180623272802703524043890625 : Int) * (998078553876604225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (992336338875706042689172643876849422778815061837904564089529232312890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F01AtanP3 * (q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (992336338875706042689172643876849422778815061837904564089529232312890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (992336338875706042689172643876849422778815061837904564089529232312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (992336338875706042689172643876849422778815061837904564089529232312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F01AtanP3 * (q11EdgeS004G027082F01AtanDown ^ 2)) = q11EdgeS004G027082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F01AtanDown ^ 2) 3 q11EdgeS004G027082F01AtanP3 q11EdgeS004G027082F01AtanP4 q11EdgeS004G027082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb9953889726a98e : q11EdgeS004G027082F01AtanP5 = N3.frac (990429618064268561220041328047149283462831559670501831579316504665715321553752068837890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanP5_exact : (q11EdgeS004G027082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G027082F01AtanP5 = N3.frac (990429618064268561220041328047149283462831559670501831579316504665715321553752068837890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cb9953889726a98e
  have hBridge2 : q11EdgeS004G027082F01AtanP4 = N3.frac (992336338875706042689172643876849422778815061837904564089529232312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9cdd970fe5068bab
  have hBridge3 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge10 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (992336338875706042689172643876849422778815061837904564089529232312890625 : Int) * (998078553876604225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (990429618064268561220041328047149283462831559670501831579316504665715321553752068837890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F01AtanP4 * (q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (990429618064268561220041328047149283462831559670501831579316504665715321553752068837890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (990429618064268561220041328047149283462831559670501831579316504665715321553752068837890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (990429618064268561220041328047149283462831559670501831579316504665715321553752068837890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F01AtanP4 * (q11EdgeS004G027082F01AtanDown ^ 2)) = q11EdgeS004G027082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F01AtanDown ^ 2) 4 q11EdgeS004G027082F01AtanP4 q11EdgeS004G027082F01AtanP5 q11EdgeS004G027082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e847efbd69b21254 : q11EdgeS004G027082F01AtanP6 = N3.frac (988526560914142614346164905597656455454311813447908400517035435138442167448496840107730894718051386962890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanP6_exact : (q11EdgeS004G027082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G027082F01AtanP6 = N3.frac (988526560914142614346164905597656455454311813447908400517035435138442167448496840107730894718051386962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e847efbd69b21254
  have hBridge2 : q11EdgeS004G027082F01AtanP5 = N3.frac (990429618064268561220041328047149283462831559670501831579316504665715321553752068837890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cb9953889726a98e
  have hBridge3 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (999038815 : Int) * (999038815 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (998078553876604225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F01AtanDown ^ 2) = (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanDown) := pow_two q11EdgeS004G027082F01AtanDown
  have hBridge10 : (q11EdgeS004G027082F01AtanDown ^ 2) = N3.frac (998078553876604225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (990429618064268561220041328047149283462831559670501831579316504665715321553752068837890625 : Int) * (998078553876604225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (988526560914142614346164905597656455454311813447908400517035435138442167448496840107730894718051386962890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F01AtanP5 * (q11EdgeS004G027082F01AtanDown ^ 2)) = N3.frac (988526560914142614346164905597656455454311813447908400517035435138442167448496840107730894718051386962890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (988526560914142614346164905597656455454311813447908400517035435138442167448496840107730894718051386962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (988526560914142614346164905597656455454311813447908400517035435138442167448496840107730894718051386962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F01AtanP5 * (q11EdgeS004G027082F01AtanDown ^ 2)) = q11EdgeS004G027082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F01AtanDown ^ 2) 5 q11EdgeS004G027082F01AtanP5 q11EdgeS004G027082F01AtanP6 q11EdgeS004G027082F01AtanP5_exact hBridge19
def q11EdgeS004G027082F01AtanSeries : QI := ⟨((1674692438252907937556172984657782842618081533246617507481589198731368244358877595168082442648108151377145261487188571294402212782226579734252091193685 : Rat) / (9009 * 2 ^ 494)), ((1674692438671985701855636823184518547370875838476992497558937153883068105323249907620488946761079216646228699173298829068378384968434576803651023685291 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS004G027082F01AtanShifted : QI := ⟨((54624641007730260926179928854416626058014166943654690156210023307702170381922463671958426926099438882457135149586548116653283301754188241436319645662906920447994340441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((54624641007930092776814039108754888804631934810297341720760346537099353535541557655335273798420579457173972112699492463327659665020653973682104704756639657542418062247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G027082F01AtanPositive : QI := ⟨((290506711214937171523367955148596844297711040536922461581047628139280463505985201799400928377492983190625830101175757971700255804681412438991842092772445980734589871193 : Rat) / (4295825958251953125 * 2 ^ 494)), ((290506711215137003375100652617380293529192746272440372334992057644742831233748442073764688296494876440017035723761319473381619700075720056615169761744878255419809225639 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G027082F01AtanValue : QI := ⟨((181719474981 : Rat) / 137438953472), ((726877899925 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_49b17f1aee43de0a : q11EdgeS004G027082F01AtanSeries.lo = N3.frac (1674692438252907937556172984657782842618081533246617507481589198731368244358877595168082442648108151377145261487188571294402212782226579734252091193685) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8bb33a918a86b39b : q11EdgeS004G027082F01AtanSeries.hi = N3.frac (1674692438671985701855636823184518547370875838476992497558937153883068105323249907620488946761079216646228699173298829068378384968434576803651023685291) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanSeries_exact : atser q11EdgeS004G027082F01AtanRatio = q11EdgeS004G027082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082F01AtanRatio q11EdgeS004G027082F01AtanDown q11EdgeS004G027082F01AtanUp q11EdgeS004G027082F01AtanH0 q11EdgeS004G027082F01AtanP6 q11EdgeS004G027082F01AtanSeries
    q11EdgeS004G027082F01AtanDown_exact q11EdgeS004G027082F01AtanUp_exact q11EdgeS004G027082F01AtanH0_exact q11EdgeS004G027082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F01AtanDown = N3.frac (999038815) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G027082F01AtanUp = N3.frac (3996155261) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082F01AtanH0 = N3.frac (1706591879022270468817935446060686345129991134515816701556964661040996905053658384825070942936397164468869576104724993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c541d8f5875afd09
  have hBridge7 : q11EdgeS004G027082F01AtanP6 = N3.frac (988526560914142614346164905597656455454311813447908400517035435138442167448496840107730894718051386962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e847efbd69b21254
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (999038815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 999038815 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G027082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (999038815 : Int) * (1706591879022270468817935446060686345129991134515816701556964661040996905053658384825070942936397164468869576104724993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (1704951528507032447777364678778964504325347363987187116280678629963274214443474384190452857122110843560339565701216772907603295 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanH0) = N3.frac (1704951528507032447777364678778964504325347363987187116280678629963274214443474384190452857122110843560339565701216772907603295) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (999038815 : Int) * (988526560914142614346164905597656455454311813447908400517035435138442167448496840107730894718051386962890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (987576404011690354177394587082869572034175960747499472681084468433718623913777856672471945398011816740512698974609375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanP6) = N3.frac (987576404011690354177394587082869572034175960747499472681084468433718623913777856672471945398011816740512698974609375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (987576404011690354177394587082869572034175960747499472681084468433718623913777856672471945398011816740512698974609375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (987576404011690354177394587082869572034175960747499472681084468433718623913777856672471945398011816740512698974609375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanP6) / (13 : Rat)) = N3.frac (987576404011690354177394587082869572034175960747499472681084468433718623913777856672471945398011816740512698974609375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((1704951528507032447777364678778964504325347363987187116280678629963274214443474384190452857122110843560339565701216772907603295 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (987576404011690354177394587082869572034175960747499472681084468433718623913777856672471945398011816740512698974609375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (1674692438252907937556172984657782842618081533246617507481589198731368244358877595168082442648108151377145261487188571294402212782226579734252091193685 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanH0) - ((q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanP6) / (13 : Rat))) = N3.frac (1674692438252907937556172984657782842618081533246617507481589198731368244358877595168082442648108151377145261487188571294402212782226579734252091193685) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((1704951528507032447777364678778964504325347363987187116280678629963274214443474384190452857122110843560339565701216772907603295 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (987576404011690354177394587082869572034175960747499472681084468433718623913777856672471945398011816740512698974609375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (1674692438252907937556172984659151623514041736077507376379286055958207612240473629437218425721357285389889757596536617410723857160228930335030899787435 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanH0) + ((q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanP6) / (13 : Rat))) = N3.frac (1674692438252907937556172984659151623514041736077507376379286055958207612240473629437218425721357285389889757596536617410723857160228930335030899787435) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3996155261 : Int) * 274877906944 - (999038815 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G027082F01AtanUp - q11EdgeS004G027082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1674692438252907937556172984659151623514041736077507376379286055958207612240473629437218425721357285389889757596536617410723857160228930335030899787435 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (1674692438671985701855636823184518547370875838476992497558937153883068105323249907620488946761079216646228699173298829068378384968434576803651023685291 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanH0) + ((q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G027082F01AtanUp - q11EdgeS004G027082F01AtanDown)) = N3.frac (1674692438671985701855636823184518547370875838476992497558937153883068105323249907620488946761079216646228699173298829068378384968434576803651023685291) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G027082F01AtanSeries.lo = N3.frac (1674692438252907937556172984657782842618081533246617507481589198731368244358877595168082442648108151377145261487188571294402212782226579734252091193685) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_49b17f1aee43de0a
  have hBridge52 : q11EdgeS004G027082F01AtanSeries.hi = N3.frac (1674692438671985701855636823184518547370875838476992497558937153883068105323249907620488946761079216646228699173298829068378384968434576803651023685291) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8bb33a918a86b39b
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1674692438252907937556172984657782842618081533246617507481589198731368244358877595168082442648108151377145261487188571294402212782226579734252091193685 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (1674692438252907937556172984657782842618081533246617507481589198731368244358877595168082442648108151377145261487188571294402212782226579734252091193685 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanH0) - ((q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanP6) / (13 : Rat))) = q11EdgeS004G027082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1674692438671985701855636823184518547370875838476992497558937153883068105323249907620488946761079216646228699173298829068378384968434576803651023685291 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (1674692438671985701855636823184518547370875838476992497558937153883068105323249907620488946761079216646228699173298829068378384968434576803651023685291 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanH0) + ((q11EdgeS004G027082F01AtanDown * q11EdgeS004G027082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G027082F01AtanUp - q11EdgeS004G027082F01AtanDown)) = q11EdgeS004G027082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f86de00fff1f5a9e : q11EdgeS004G027082F01AtanShifted.lo = N3.frac (54624641007730260926179928854416626058014166943654690156210023307702170381922463671958426926099438882457135149586548116653283301754188241436319645662906920447994340441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3005a89f88a61759 : q11EdgeS004G027082F01AtanShifted.hi = N3.frac (54624641007930092776814039108754888804631934810297341720760346537099353535541557655335273798420579457173972112699492463327659665020653973682104704756639657542418062247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanShifted_exact : atanS q11EdgeS004G027082F01AtanReduced = q11EdgeS004G027082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082F01AtanReduced q11EdgeS004G027082F01AtanRatio q11EdgeS004G027082F01AtanIndex q11EdgeS004G027082F01AtanSeries q11EdgeS004G027082F01AtanShifted
    q11EdgeS004G027082F01AtanIndex_exact q11EdgeS004G027082F01AtanRatio_exact q11EdgeS004G027082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082F01AtanSeries.lo = N3.frac (1674692438252907937556172984657782842618081533246617507481589198731368244358877595168082442648108151377145261487188571294402212782226579734252091193685) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_49b17f1aee43de0a
  have hBridge9 : q11EdgeS004G027082F01AtanSeries.hi = N3.frac (1674692438671985701855636823184518547370875838476992497558937153883068105323249907620488946761079216646228699173298829068378384968434576803651023685291) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8bb33a918a86b39b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (1674692438252907937556172984657782842618081533246617507481589198731368244358877595168082442648108151377145261487188571294402212782226579734252091193685 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (54624641007730260926179928854416626058014166943654690156210023307702170381922463671958426926099438882457135149586548116653283301754188241436319645662906920447994340441 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G027082F01AtanSeries.lo) = N3.frac (54624641007730260926179928854416626058014166943654690156210023307702170381922463671958426926099438882457135149586548116653283301754188241436319645662906920447994340441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (1674692438671985701855636823184518547370875838476992497558937153883068105323249907620488946761079216646228699173298829068378384968434576803651023685291 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (54624641007930092776814039108754888804631934810297341720760346537099353535541557655335273798420579457173972112699492463327659665020653973682104704756639657542418062247 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G027082F01AtanSeries.hi) = N3.frac (54624641007930092776814039108754888804631934810297341720760346537099353535541557655335273798420579457173972112699492463327659665020653973682104704756639657542418062247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082F01AtanShifted.lo = N3.frac (54624641007730260926179928854416626058014166943654690156210023307702170381922463671958426926099438882457135149586548116653283301754188241436319645662906920447994340441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f86de00fff1f5a9e
  have hBridge21 : q11EdgeS004G027082F01AtanShifted.hi = N3.frac (54624641007930092776814039108754888804631934810297341720760346537099353535541557655335273798420579457173972112699492463327659665020653973682104704756639657542418062247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3005a89f88a61759
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (54624641007730260926179928854416626058014166943654690156210023307702170381922463671958426926099438882457135149586548116653283301754188241436319645662906920447994340441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54624641007730260926179928854416626058014166943654690156210023307702170381922463671958426926099438882457135149586548116653283301754188241436319645662906920447994340441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G027082F01AtanSeries.lo) = q11EdgeS004G027082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (54624641007930092776814039108754888804631934810297341720760346537099353535541557655335273798420579457173972112699492463327659665020653973682104704756639657542418062247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (54624641007930092776814039108754888804631934810297341720760346537099353535541557655335273798420579457173972112699492463327659665020653973682104704756639657542418062247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G027082F01AtanSeries.hi) = q11EdgeS004G027082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3c42cbb2b79f16fe : q11EdgeS004G027082F01AtanPositive.lo = N3.frac (290506711214937171523367955148596844297711040536922461581047628139280463505985201799400928377492983190625830101175757971700255804681412438991842092772445980734589871193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_638a37c6f788b9dd : q11EdgeS004G027082F01AtanPositive.hi = N3.frac (290506711215137003375100652617380293529192746272440372334992057644742831233748442073764688296494876440017035723761319473381619700075720056615169761744878255419809225639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F01AtanPositive_exact : atanP q11EdgeS004G027082F01AtanMagnitude = q11EdgeS004G027082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082F01AtanMagnitude q11EdgeS004G027082F01AtanReduced q11EdgeS004G027082F01AtanShifted q11EdgeS004G027082F01AtanPositive
    q11EdgeS004G027082F01AtanReduced_exact q11EdgeS004G027082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F01AtanMagnitude = N3.frac (20994303683177524280101) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (1 : Int) * 5329722035150000000000 < (20994303683177524280101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15664581648027524280100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082F01AtanShifted.lo = N3.frac (54624641007730260926179928854416626058014166943654690156210023307702170381922463671958426926099438882457135149586548116653283301754188241436319645662906920447994340441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f86de00fff1f5a9e
  have hBridge24 : q11EdgeS004G027082F01AtanShifted.hi = N3.frac (54624641007930092776814039108754888804631934810297341720760346537099353535541557655335273798420579457173972112699492463327659665020653973682104704756639657542418062247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3005a89f88a61759
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (54624641007930092776814039108754888804631934810297341720760346537099353535541557655335273798420579457173972112699492463327659665020653973682104704756639657542418062247 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (290506711214937171523367955148596844297711040536922461581047628139280463505985201799400928377492983190625830101175757971700255804681412438991842092772445980734589871193 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082F01AtanShifted.hi) = N3.frac (290506711214937171523367955148596844297711040536922461581047628139280463505985201799400928377492983190625830101175757971700255804681412438991842092772445980734589871193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (54624641007730260926179928854416626058014166943654690156210023307702170381922463671958426926099438882457135149586548116653283301754188241436319645662906920447994340441 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (290506711215137003375100652617380293529192746272440372334992057644742831233748442073764688296494876440017035723761319473381619700075720056615169761744878255419809225639 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082F01AtanShifted.lo) = N3.frac (290506711215137003375100652617380293529192746272440372334992057644742831233748442073764688296494876440017035723761319473381619700075720056615169761744878255419809225639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082F01AtanPositive.lo = N3.frac (290506711214937171523367955148596844297711040536922461581047628139280463505985201799400928377492983190625830101175757971700255804681412438991842092772445980734589871193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3c42cbb2b79f16fe
  have hBridge46 : q11EdgeS004G027082F01AtanPositive.hi = N3.frac (290506711215137003375100652617380293529192746272440372334992057644742831233748442073764688296494876440017035723761319473381619700075720056615169761744878255419809225639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_638a37c6f788b9dd
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (290506711214937171523367955148596844297711040536922461581047628139280463505985201799400928377492983190625830101175757971700255804681412438991842092772445980734589871193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (290506711214937171523367955148596844297711040536922461581047628139280463505985201799400928377492983190625830101175757971700255804681412438991842092772445980734589871193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082F01AtanShifted.hi) = q11EdgeS004G027082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (290506711215137003375100652617380293529192746272440372334992057644742831233748442073764688296494876440017035723761319473381619700075720056615169761744878255419809225639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (290506711215137003375100652617380293529192746272440372334992057644742831233748442073764688296494876440017035723761319473381619700075720056615169761744878255419809225639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082F01AtanShifted.lo) = q11EdgeS004G027082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082F01AtanValue_exact : atanI q11EdgeS004G027082F01AtanArgument = q11EdgeS004G027082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082F01AtanArgument q11EdgeS004G027082F01AtanMagnitude q11EdgeS004G027082F01AtanPositive q11EdgeS004G027082F01AtanValue
    q11EdgeS004G027082F01AtanMagnitude_exact q11EdgeS004G027082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F01AtanArgument = N3.frac (20994303683177524280101) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (0 : Int) * 5329722035150000000000 ≤ (20994303683177524280101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20994303683177524280101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082F01AtanPositive.lo = N3.frac (290506711214937171523367955148596844297711040536922461581047628139280463505985201799400928377492983190625830101175757971700255804681412438991842092772445980734589871193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3c42cbb2b79f16fe
  have hBridge10 : q11EdgeS004G027082F01AtanPositive.hi = N3.frac (290506711215137003375100652617380293529192746272440372334992057644742831233748442073764688296494876440017035723761319473381619700075720056615169761744878255419809225639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_638a37c6f788b9dd
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1453755799848 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (290506711214937171523367955148596844297711040536922461581047628139280463505985201799400928377492983190625830101175757971700255804681412438991842092772445980734589871193 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78248495848905583684482832964872159986517008339569906643738579300719933446730282775281743729340999200100925513597945978798006211765021555311317294517645503177601056768 rfl
  have hInt13 : (290506711214937171523367955148596844297711040536922461581047628139280463505985201799400928377492983190625830101175757971700255804681412438991842092772445980734589871193 : Int) * 1099511627776 < ((1453755799848 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141468947040131713288304740810179677892304246873467008185090678896662675889420252159591988165182431801296580911970431096710515763974885962847809233482354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G027082F01AtanPositive.lo) = N3.frac (1453755799848) 1099511627776 := root129_rdn_cert (1453755799848 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1453755799850 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (290506711215137003375100652617380293529192746272440372334992057644742831233748442073764688296494876440017035723761319473381619700075720056615169761744878255419809225639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78248497539978766657140470144126819732029144598668090013519944967388065712478259125845571698727983306877655636664946412080842253526703778850890375581535917718963748863 rfl
  have hInt17 : (290506711215137003375100652617380293529192746272440372334992057644742831233748442073764688296494876440017035723761319473381619700075720056615169761744878255419809225639 : Int) * 1099511627776 ≤ (1453755799850 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 141468945349058530315647103630925018146792110614368824815309313229994543623672275809028160195795447694519850788903430663427679722213203739308236152418464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G027082F01AtanPositive.hi) = N3.frac (1453755799850) 1099511627776 := root129_rup_cert (1453755799850 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082F01AtanValue.lo = N3.frac (181719474981) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G027082F01AtanValue.hi = N3.frac (726877899925) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1453755799848 : Int) * 137438953472 = (181719474981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082F01AtanPositive.lo) = q11EdgeS004G027082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1453755799850 : Int) * 549755813888 = (726877899925 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082F01AtanPositive.hi) = q11EdgeS004G027082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082F01 : EV := ⟨⟨((143618437183 : Rat) / 68719476736), ((2297894994941 : Rat) / 1099511627776)⟩, ⟨((2792592028921 : Rat) / 2199023255552), ((2792592028927 : Rat) / 2199023255552)⟩, ⟨((181719474981 : Rat) / 137438953472), ((726877899925 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G027082F01AtU_exact : edge q11EdgeS004G027082F01U q11EdgeS004G027082Y = q11EdgeS004G027082F01 := by
  refine q11Edge082_exact q11EdgeS004G027082F01U q11EdgeS004G027082Y q11EdgeS004G027082F01LogArgument q11EdgeS004G027082F01AtanArgument q11EdgeS004G027082F01LogValue q11EdgeS004G027082F01AtanValue q11EdgeS004G027082F01
    q11EdgeS004G027082F01LogArgument_exact q11EdgeS004G027082F01AtanArgument_exact q11EdgeS004G027082F01LogValue_exact q11EdgeS004G027082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F01U = N3.frac (20994303683177524280101) (6083348409525503245000) := rfl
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
  have hInt18 : (0 : Int) * 6083348409525503245000 ≤ (20994303683177524280101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20994303683177524280101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082F01LogValue.lo = N3.frac (2792592028921) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G027082F01LogValue.hi = N3.frac (2792592028927) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2792592028921 : Int) * (2199023255552 : Int) = (2792592028921 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.lo) = N3.frac (2792592028921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2792592028927 : Int) * (2199023255552 : Int) = (2792592028927 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.hi) = N3.frac (2792592028927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082F01AtanValue.lo = N3.frac (181719474981) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G027082F01AtanValue.hi = N3.frac (726877899925) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2792592028921 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (593568773369 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.lo) - (1 : Rat)) = N3.frac (593568773369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20994303683177524280101 : Int) * (593568773369 : Int) * (13377424624171853473391040266240000 : Int) = (12461563084959961887209765345430269 : Int) * 6083348409525503245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.lo) - (1 : Rat))) = N3.frac (12461563084959961887209765345430269) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1306389123454282565760843776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (181719474981 : Int) * (1306389123454282565760843776 : Int) = (1513303578159570043097109375 : Int) * 1216669681905100649 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082F01AtanValue.lo) = N3.frac (1513303578159570043097109375) (1306389123454282565760843776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1306389123454282565760843776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12461563084959961887209765345430269 : Int) * 1306389123454282565760843776 + (1513303578159570043097109375 : Int) * 13377424624171853473391040266240000) * (13377424624171853473391040266240000 : Int) = (27957791725313959128524165345430269 : Int) * 13377424624171853473391040266240000 * 1306389123454282565760843776 := rfl
  have hBridge57 : ((q11EdgeS004G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F01AtanValue.lo)) = N3.frac (27957791725313959128524165345430269) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2792592028927 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (593568773375 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.hi) - (1 : Rat)) = N3.frac (593568773375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (107019396993374827787128322129920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20994303683177524280101 : Int) * (593568773375 : Int) * (107019396993374827787128322129920 : Int) = (99692504680687421674470643928887 : Int) * 6083348409525503245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.hi) - (1 : Rat))) = N3.frac (99692504680687421674470643928887) (107019396993374827787128322129920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (307385676106890015473139712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (726877899925 : Int) * (307385676106890015473139712 : Int) = (356071430155682815474609375 : Int) * 1216669681905100649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082F01AtanValue.hi) = N3.frac (356071430155682815474609375) (307385676106890015473139712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (107019396993374827787128322129920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (307385676106890015473139712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (107019396993374827787128322129920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((99692504680687421674470643928887 : Int) * 307385676106890015473139712 + (356071430155682815474609375 : Int) * 107019396993374827787128322129920) * (107019396993374827787128322129920 : Int) = (223662333803689950710110643928887 : Int) * 107019396993374827787128322129920 * 307385676106890015473139712 := rfl
  have hBridge77 : ((q11EdgeS004G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F01AtanValue.hi)) = N3.frac (223662333803689950710110643928887) (107019396993374827787128322129920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13377424624171853473391040266240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2297894994928 : Int) * 13377424624171853473391040266240000 ≤ (27957791725313959128524165345430269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11251122620475775953595821660831744 rfl
  have hInt80 : (27957791725313959128524165345430269 : Int) * 1099511627776 < ((2297894994928 : Int)+1) * 13377424624171853473391040266240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2126302003696077519795218605408255 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F01AtanValue.lo))) = N3.frac (2297894994928) 1099511627776 := root129_rdn_cert (2297894994928 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (107019396993374827787128322129920 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2297894994941 : Int)-1) * 107019396993374827787128322129920 < (223662333803689950710110643928887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101306229060354029450868935360511 rfl
  have hInt84 : (223662333803689950710110643928887 : Int) * 1099511627776 ≤ (2297894994941 : Int) * 107019396993374827787128322129920 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5713167933020798336259386769408 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F01AtanValue.hi))) = N3.frac (2297894994941) 1099511627776 := root129_rup_cert (2297894994941 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082F01.g.lo = N3.frac (143618437183) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2297894994928 : Int) * 68719476736 = (143618437183 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F01AtanValue.lo))) = q11EdgeS004G027082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082F01.g.hi = N3.frac (2297894994941) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2297894994941 : Int) * 1099511627776 = (2297894994941 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F01AtanValue.hi))) = q11EdgeS004G027082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082F01.l.lo = N3.frac (2792592028921) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2792592028921 : Int) * 2199023255552 = (2792592028921 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.lo) = q11EdgeS004G027082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082F01.l.hi = N3.frac (2792592028927) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2792592028927 : Int) * 2199023255552 = (2792592028927 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F01LogValue.hi) = q11EdgeS004G027082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082F01.a.lo = N3.frac (181719474981) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (181719474981 : Int) * 137438953472 = (181719474981 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G027082F01AtanValue.lo = q11EdgeS004G027082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082F01.a.hi = N3.frac (726877899925) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (726877899925 : Int) * 549755813888 = (726877899925 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G027082F01AtanValue.hi = q11EdgeS004G027082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082F01_exact : edge (q11EdgeS004G027082X + frequencyEdge 1) q11EdgeS004G027082Y = q11EdgeS004G027082F01 := by
  rw [q11EdgeS004G027082F01U_exact]
  exact q11EdgeS004G027082F01AtU_exact

end Li2Lean.P0.Q11Data
end
