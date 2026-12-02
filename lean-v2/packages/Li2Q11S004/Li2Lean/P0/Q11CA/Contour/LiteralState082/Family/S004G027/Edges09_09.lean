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
def q11EdgeS004G027082F00U : Rat := ((14910955273652021035101 : Rat) / 6083348409525503245000)
def q11EdgeS004G027082F00LogArgument : Rat := ((250742524144814475347839979505360179474080201 : Rat) / 37007127871676469940066328070505530025000000)
def q11EdgeS004G027082F00AtanArgument : Rat := ((14910955273652021035101 : Rat) / 5329722035150000000000)
theorem q11EdgeS004G027082F00U_exact : q11EdgeS004G027082X + frequencyEdge 0 = q11EdgeS004G027082F00U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 2 + (1 : Int) * 6083348409525503245000) * (6083348409525503245000 : Int) = (14910955273652021035101 : Int) * 6083348409525503245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G027082X + frequencyEdge 0) = N3.frac (14910955273652021035101) (6083348409525503245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082F00U = N3.frac (14910955273652021035101) (6083348409525503245000) := rfl
  have hInt9 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14910955273652021035101 : Int) * 6083348409525503245000 = (14910955273652021035101 : Int) * 6083348409525503245000 := rfl
  have hBridge12 : (q11EdgeS004G027082X + frequencyEdge 0) = q11EdgeS004G027082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082F00LogArgument_exact : q11EdgeS004G027082F00U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082F00LogArgument := by
  have hBridge1 : q11EdgeS004G027082F00U = N3.frac (14910955273652021035101) (6083348409525503245000) := rfl
  have hInt2 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14910955273652021035101 : Int) * (14910955273652021035101 : Int) * (37007127871676469940066328070505530025000000 : Int) = (222336587172851017512317479505360179474080201 : Int) * 6083348409525503245000 * 6083348409525503245000 := rfl
  have hBridge6 : (q11EdgeS004G027082F00U * q11EdgeS004G027082F00U) = N3.frac (222336587172851017512317479505360179474080201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00U ^ 2) = (q11EdgeS004G027082F00U * q11EdgeS004G027082F00U) := pow_two q11EdgeS004G027082F00U
  have hBridge8 : (q11EdgeS004G027082F00U ^ 2) = N3.frac (222336587172851017512317479505360179474080201) (37007127871676469940066328070505530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((222336587172851017512317479505360179474080201 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 37007127871676469940066328070505530025000000) * (37007127871676469940066328070505530025000000 : Int) = (250742524144814475347839979505360179474080201 : Int) * 37007127871676469940066328070505530025000000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082F00U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (250742524144814475347839979505360179474080201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082F00LogArgument = N3.frac (250742524144814475347839979505360179474080201) (37007127871676469940066328070505530025000000) := rfl
  have hInt23 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250742524144814475347839979505360179474080201 : Int) * 37007127871676469940066328070505530025000000 = (250742524144814475347839979505360179474080201 : Int) * 37007127871676469940066328070505530025000000 := rfl
  have hBridge26 : ((q11EdgeS004G027082F00U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082F00AtanArgument_exact : q11EdgeS004G027082F00U / q11EdgeS004G027082Y = q11EdgeS004G027082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G027082F00U = N3.frac (14910955273652021035101) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14910955273652021035101 : Int) * 1216669681905100649 * (5329722035150000000000 : Int) = (14910955273652021035101 : Int) * 6083348409525503245000 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082F00U / q11EdgeS004G027082Y) = N3.frac (14910955273652021035101) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082F00AtanArgument = N3.frac (14910955273652021035101) (5329722035150000000000) := rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14910955273652021035101 : Int) * 5329722035150000000000 = (14910955273652021035101 : Int) * 5329722035150000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082F00U / q11EdgeS004G027082Y) = q11EdgeS004G027082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082F00LogK : Int := 3
def q11EdgeS004G027082F00LogDown : Rat := ((116402542197 : Rat) / 137438953472)
def q11EdgeS004G027082F00LogUp : Rat := ((931220337577 : Rat) / 1099511627776)
def q11EdgeS004G027082F00LogY : Rat := ((-21036411275 : Rat) / 253841495669)
theorem q11EdgeS004G027082F00LogK_exact : logRed q11EdgeS004G027082F00LogArgument = q11EdgeS004G027082F00LogK := by
  have hBridge1 : q11EdgeS004G027082F00LogArgument = N3.frac (250742524144814475347839979505360179474080201) (37007127871676469940066328070505530025000000) := rfl
  have hInt2 : (37007127871676469940066328070505530025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16654107112350881692137550679063138774959801 : Int) * 250742524144814475347839979505360179474080201 + (-112840230920081779851080443116431958220177809 : Int) * 37007127871676469940066328070505530025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082F00LogArgument.num = (250742524144814475347839979505360179474080201 : Int) ∧ q11EdgeS004G027082F00LogArgument.den = (37007127871676469940066328070505530025000000 : Nat) := N3.canonical hInt2 (16654107112350881692137550679063138774959801) (-112840230920081779851080443116431958220177809) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 250742524144814475347839979505360179474080201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (250742524144814475347839979505360179474080201 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 250742524144814475347839979505360179474080201 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37007127871676469940066328070505530025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37007127871676469940066328070505530025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37007127871676469940066328070505530025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (296057022973411759520530624564044240200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250742524144814475347839979505360179474080201 : Int) * 1 * (296057022973411759520530624564044240200000000 : Int) = (250742524144814475347839979505360179474080201 : Int) * 37007127871676469940066328070505530025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082F00LogArgument / pow2z (3 : Int)) = N3.frac (250742524144814475347839979505360179474080201) (296057022973411759520530624564044240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (296057022973411759520530624564044240200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296057022973411759520530624564044240199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (250742524144814475347839979505360179474080201 : Int) * 3 ≤ (4 : Int) * 296057022973411759520530624564044240200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 432000519459203612038602559740096422377759397 rfl
  have hBridge42 : (q11EdgeS004G027082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (296057022973411759520530624564044240200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296057022973411759520530624564044240199999999 rfl
  have hInt45 : (2 : Int) * 296057022973411759520530624564044240200000000 ≤ (250742524144814475347839979505360179474080201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160113526487619907002458689387992058022240603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G027082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G027082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 250742524144814475347839979505360179474080201 : Int) - (Nat.log2 37007127871676469940066328070505530025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G027082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G027082F00LogDown_exact : rdn (q11EdgeS004G027082F00LogArgument / pow2z q11EdgeS004G027082F00LogK) = q11EdgeS004G027082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G027082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G027082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F00LogArgument = N3.frac (250742524144814475347839979505360179474080201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296057022973411759520530624564044240200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (250742524144814475347839979505360179474080201 : Int) * 1 * (296057022973411759520530624564044240200000000 : Int) = (250742524144814475347839979505360179474080201 : Int) * 37007127871676469940066328070505530025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F00LogArgument / pow2z q11EdgeS004G027082F00LogK) = N3.frac (250742524144814475347839979505360179474080201) (296057022973411759520530624564044240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (296057022973411759520530624564044240200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (931220337576 : Int) * 296057022973411759520530624564044240200000000 ≤ (250742524144814475347839979505360179474080201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81860166074299562333655059874995646683262976 rfl
  have hInt18 : (250742524144814475347839979505360179474080201 : Int) * 1099511627776 < ((931220337576 : Int)+1) * 296057022973411759520530624564044240200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214196856899112197186875564689048593516737023 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082F00LogArgument / pow2z q11EdgeS004G027082F00LogK)) = N3.frac (931220337576) 1099511627776 := root129_rdn_cert (931220337576 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082F00LogDown = N3.frac (116402542197) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (931220337576 : Int) * 137438953472 = (116402542197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082F00LogArgument / pow2z q11EdgeS004G027082F00LogK)) = q11EdgeS004G027082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082F00LogUp_exact : rup (q11EdgeS004G027082F00LogArgument / pow2z q11EdgeS004G027082F00LogK) = q11EdgeS004G027082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G027082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G027082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F00LogArgument = N3.frac (250742524144814475347839979505360179474080201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296057022973411759520530624564044240200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (250742524144814475347839979505360179474080201 : Int) * 1 * (296057022973411759520530624564044240200000000 : Int) = (250742524144814475347839979505360179474080201 : Int) * 37007127871676469940066328070505530025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F00LogArgument / pow2z q11EdgeS004G027082F00LogK) = N3.frac (250742524144814475347839979505360179474080201) (296057022973411759520530624564044240200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (296057022973411759520530624564044240200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((931220337577 : Int)-1) * 296057022973411759520530624564044240200000000 < (250742524144814475347839979505360179474080201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81860166074299562333655059874995646683262975 rfl
  have hInt18 : (250742524144814475347839979505360179474080201 : Int) * 1099511627776 ≤ (931220337577 : Int) * 296057022973411759520530624564044240200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214196856899112197186875564689048593516737024 rfl
  have hBridge19 : (rup (q11EdgeS004G027082F00LogArgument / pow2z q11EdgeS004G027082F00LogK)) = N3.frac (931220337577) 1099511627776 := root129_rup_cert (931220337577 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082F00LogUp = N3.frac (931220337577) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (931220337577 : Int) * 1099511627776 = (931220337577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082F00LogArgument / pow2z q11EdgeS004G027082F00LogK)) = q11EdgeS004G027082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082F00LogY_exact : logCoordinate q11EdgeS004G027082F00LogDown = q11EdgeS004G027082F00LogY := by
  have hBridge1 : q11EdgeS004G027082F00LogDown = N3.frac (116402542197) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((116402542197 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-21036411275 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082F00LogDown - (1 : Rat)) = N3.frac (-21036411275) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((116402542197 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (253841495669 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082F00LogDown + (1 : Rat)) = N3.frac (253841495669) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21036411275 : Int) * 137438953472 * (253841495669 : Int) = (-21036411275 : Int) * 137438953472 * (253841495669 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082F00LogDown - (1 : Rat)) / (q11EdgeS004G027082F00LogDown + (1 : Rat))) = N3.frac (-21036411275) (253841495669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082F00LogDown = ((q11EdgeS004G027082F00LogDown - (1 : Rat)) / (q11EdgeS004G027082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082F00LogDown = N3.frac (-21036411275) (253841495669) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt23 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21036411275 : Int) * 253841495669 = (-21036411275 : Int) * 253841495669 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082F00LogDown = q11EdgeS004G027082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082F00LogH0 : Rat := ((70139702246089258616491955139212091364702080099107917348127098242159486428898721267454615138258463919775251987717588 : Rat) / 69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463)
def q11EdgeS004G027082F00LogH1 : Rat := ((363508810954663624463768654113561697305619394668752363282781599227572246223569360508599808661 : Rat) / 1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983)
def q11EdgeS004G027082F00LogH2 : Rat := ((16937640151634224415296607119539960880936842474108597985858913738032928 : Rat) / 84272574547623299963521980773452453156263686189167804794315654134086515)
def q11EdgeS004G027082F00LogH3 : Rat := ((37568133021870017353888483232897953784439800989 : Rat) / 261571860568819330445675663405348565107886129423)
def q11EdgeS004G027082F00LogH4 : Rat := ((64797575413836629769436 : Rat) / 579919544311274511818049)
def q11EdgeS004G027082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082F00LogP1 : Rat := ((442530599330947125625 : Rat) / 64435504923474945757561)
def q11EdgeS004G027082F00LogP2 : Rat := ((195833331344207260589844998709449531640625 : Rat) / 4151934294743163975328185133418231192188668721)
def q11EdgeS004G027082F00LogP3 : Rat := ((86662241488727992318906810982511472584369391006842334228515625 : Rat) / 267531982690867618931815811979214137004011702187834300934335409949481)
def q11EdgeS004G027082F00LogP4 : Rat := ((38350693665370069909867379984689867924030418634906191521649417632602173004150390625 : Rat) / 17238558387864414427013216214665830425018978704158618149354342890708204938189486750283775841)
def q11EdgeS004G027082F00LogP5 : Rat := ((16971355452493774428164607913761330312534835949244552155171878628562221272693183294217777347564697265625 : Rat) / 1110775213874847799441106112765154990868827136289916601784048051603710612478454347226920356814163265191531254883801)
def q11EdgeS004G027082F00LogP6 : Rat := ((7510344099850607346429552295885146879657338310195512127798355323397470498529490903070024559819078768163466513156890869140625 : Rat) / 71573361762506691262196880963993667492117365417266688291340227447339288681416940679973172849361977098814781912454256282064718846972169361)
theorem q11EdgeS004G027082F00LogH6_exact : hsum (q11EdgeS004G027082F00LogY ^ 2) 6 0 = q11EdgeS004G027082F00LogH6 := by
  have hBridge1 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt2 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge6 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge8 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082F00LogH5_exact : hsum (q11EdgeS004G027082F00LogY ^ 2) 5 1 = q11EdgeS004G027082F00LogH5 := by
  have hBridge1 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt2 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge6 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge8 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (442530599330947125625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 64435504923474945757561 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH6)) = q11EdgeS004G027082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F00LogY ^ 2) 5 0 q11EdgeS004G027082F00LogH6 q11EdgeS004G027082F00LogH5 q11EdgeS004G027082F00LogH6_exact hBridge32
theorem q11EdgeS004G027082F00LogH4_exact : hsum (q11EdgeS004G027082F00LogY ^ 2) 4 2 = q11EdgeS004G027082F00LogH4 := by
  have hBridge1 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt2 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge6 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge8 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F00LogH4 = N3.frac (64797575413836629769436) (579919544311274511818049) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (442530599330947125625 : Int) * (1 : Int) * (64435504923474945757561 : Int) = (40230054484631556875 : Int) * 64435504923474945757561 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH5) = N3.frac (40230054484631556875) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (579919544311274511818049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64435504923474945757561 + (40230054484631556875 : Int) * 9) * (579919544311274511818049 : Int) = (64797575413836629769436 : Int) * 9 * 64435504923474945757561 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH5)) = N3.frac (64797575413836629769436) (579919544311274511818049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (579919544311274511818049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (579919544311274511818049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64797575413836629769436 : Int) * 579919544311274511818049 = (64797575413836629769436 : Int) * 579919544311274511818049 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH5)) = q11EdgeS004G027082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F00LogY ^ 2) 4 1 q11EdgeS004G027082F00LogH5 q11EdgeS004G027082F00LogH4 q11EdgeS004G027082F00LogH5_exact hBridge32
theorem q11EdgeS004G027082F00LogH3_exact : hsum (q11EdgeS004G027082F00LogY ^ 2) 3 3 = q11EdgeS004G027082F00LogH3 := by
  have hBridge1 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt2 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge6 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge8 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F00LogH3 = N3.frac (37568133021870017353888483232897953784439800989) (261571860568819330445675663405348565107886129423) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F00LogH4 = N3.frac (64797575413836629769436) (579919544311274511818049) := rfl
  have hInt19 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (579919544311274511818049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37367408652688475777953666200764080729698018489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (442530599330947125625 : Int) * (64797575413836629769436 : Int) * (37367408652688475777953666200764080729698018489 : Int) = (28674909883077367990688147447696150677397500 : Int) * 64435504923474945757561 * 579919544311274511818049 := rfl
  have hBridge23 : ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH4) = N3.frac (28674909883077367990688147447696150677397500) (37367408652688475777953666200764080729698018489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37367408652688475777953666200764080729698018489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261571860568819330445675663405348565107886129423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37367408652688475777953666200764080729698018489 + (28674909883077367990688147447696150677397500 : Int) * 7) * (261571860568819330445675663405348565107886129423 : Int) = (37568133021870017353888483232897953784439800989 : Int) * 7 * 37367408652688475777953666200764080729698018489 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH4)) = N3.frac (37568133021870017353888483232897953784439800989) (261571860568819330445675663405348565107886129423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261571860568819330445675663405348565107886129423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261571860568819330445675663405348565107886129423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37568133021870017353888483232897953784439800989 : Int) * 261571860568819330445675663405348565107886129423 = (37568133021870017353888483232897953784439800989 : Int) * 261571860568819330445675663405348565107886129423 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH4)) = q11EdgeS004G027082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F00LogY ^ 2) 3 2 q11EdgeS004G027082F00LogH4 q11EdgeS004G027082F00LogH3 q11EdgeS004G027082F00LogH4_exact hBridge32
theorem q11EdgeS004G027082F00LogH2_exact : hsum (q11EdgeS004G027082F00LogY ^ 2) 2 4 = q11EdgeS004G027082F00LogH2 := by
  have hBridge1 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt2 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge6 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge8 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F00LogH2 = N3.frac (16937640151634224415296607119539960880936842474108597985858913738032928) (84272574547623299963521980773452453156263686189167804794315654134086515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F00LogH3 = N3.frac (37568133021870017353888483232897953784439800989) (261571860568819330445675663405348565107886129423) := rfl
  have hInt19 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (261571860568819330445675663405348565107886129423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16854514909524659992704396154690490631252737237833560958863130826817303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (442530599330947125625 : Int) * (37568133021870017353888483232897953784439800989 : Int) * (16854514909524659992704396154690490631252737237833560958863130826817303 : Int) = (16625048421912884518442192969894049936821047255007405399156582243125 : Int) * 64435504923474945757561 * 261571860568819330445675663405348565107886129423 := rfl
  have hBridge23 : ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH3) = N3.frac (16625048421912884518442192969894049936821047255007405399156582243125) (16854514909524659992704396154690490631252737237833560958863130826817303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16854514909524659992704396154690490631252737237833560958863130826817303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84272574547623299963521980773452453156263686189167804794315654134086515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16854514909524659992704396154690490631252737237833560958863130826817303 + (16625048421912884518442192969894049936821047255007405399156582243125 : Int) * 5) * (84272574547623299963521980773452453156263686189167804794315654134086515 : Int) = (16937640151634224415296607119539960880936842474108597985858913738032928 : Int) * 5 * 16854514909524659992704396154690490631252737237833560958863130826817303 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH3)) = N3.frac (16937640151634224415296607119539960880936842474108597985858913738032928) (84272574547623299963521980773452453156263686189167804794315654134086515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84272574547623299963521980773452453156263686189167804794315654134086515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84272574547623299963521980773452453156263686189167804794315654134086515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16937640151634224415296607119539960880936842474108597985858913738032928 : Int) * 84272574547623299963521980773452453156263686189167804794315654134086515 = (16937640151634224415296607119539960880936842474108597985858913738032928 : Int) * 84272574547623299963521980773452453156263686189167804794315654134086515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH3)) = q11EdgeS004G027082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F00LogY ^ 2) 2 3 q11EdgeS004G027082F00LogH3 q11EdgeS004G027082F00LogH2 q11EdgeS004G027082F00LogH3_exact hBridge32
theorem q11EdgeS004G027082F00LogH1_exact : hsum (q11EdgeS004G027082F00LogY ^ 2) 1 5 = q11EdgeS004G027082F00LogH1 := by
  have hBridge1 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt2 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge6 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge8 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F00LogH1 = N3.frac (363508810954663624463768654113561697305619394668752363282781599227572246223569360508599808661) (1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F00LogH2 = N3.frac (16937640151634224415296607119539960880936842474108597985858913738032928) (84272574547623299963521980773452453156263686189167804794315654134086515) := rfl
  have hInt19 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84272574547623299963521980773452453156263686189167804794315654134086515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (442530599330947125625 : Int) * (16937640151634224415296607119539960880936842474108597985858913738032928 : Int) * (1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 : Int) = (1499084809510921496491113605579258380220841881421382146340398522699942521590138752640516000 : Int) * 64435504923474945757561 * 84272574547623299963521980773452453156263686189167804794315654134086515 := rfl
  have hBridge23 : ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH2) = N3.frac (1499084809510921496491113605579258380220841881421382146340398522699942521590138752640516000) (1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 + (1499084809510921496491113605579258380220841881421382146340398522699942521590138752640516000 : Int) * 3) * (1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 : Int) = (363508810954663624463768654113561697305619394668752363282781599227572246223569360508599808661 : Int) * 3 * 1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH2)) = N3.frac (363508810954663624463768654113561697305619394668752363282781599227572246223569360508599808661) (1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (363508810954663624463768654113561697305619394668752363282781599227572246223569360508599808661 : Int) * 1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 = (363508810954663624463768654113561697305619394668752363282781599227572246223569360508599808661 : Int) * 1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH2)) = q11EdgeS004G027082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F00LogY ^ 2) 1 4 q11EdgeS004G027082F00LogH2 q11EdgeS004G027082F00LogH1 q11EdgeS004G027082F00LogH2_exact hBridge32
theorem q11EdgeS004G027082F00LogH0_exact : hsum (q11EdgeS004G027082F00LogY ^ 2) 0 6 = q11EdgeS004G027082F00LogH0 := by
  have hBridge1 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt2 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge6 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge8 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F00LogH0 = N3.frac (70139702246089258616491955139212091364702080099107917348127098242159486428898721267454615138258463919775251987717588) (69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F00LogH1 = N3.frac (363508810954663624463768654113561697305619394668752363282781599227572246223569360508599808661) (1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983) := rfl
  have hInt19 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (442530599330947125625 : Int) * (363508810954663624463768654113561697305619394668752363282781599227572246223569360508599808661 : Int) * (69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 : Int) = (160863771973847251702270035007326939965970512843171435732070991125717842756097392158632658966178212708782930038125 : Int) * 64435504923474945757561 * 1086029178435458108901832621523947316776195658361992943409323602114616911105937665267877877983 := rfl
  have hBridge23 : ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH1) = N3.frac (160863771973847251702270035007326939965970512843171435732070991125717842756097392158632658966178212708782930038125) (69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 + (160863771973847251702270035007326939965970512843171435732070991125717842756097392158632658966178212708782930038125 : Int) * 1) * (69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 : Int) = (70139702246089258616491955139212091364702080099107917348127098242159486428898721267454615138258463919775251987717588 : Int) * 1 * 69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH1)) = N3.frac (70139702246089258616491955139212091364702080099107917348127098242159486428898721267454615138258463919775251987717588) (69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70139702246089258616491955139212091364702080099107917348127098242159486428898721267454615138258463919775251987717588 : Int) * 69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 = (70139702246089258616491955139212091364702080099107917348127098242159486428898721267454615138258463919775251987717588 : Int) * 69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082F00LogY ^ 2) * q11EdgeS004G027082F00LogH1)) = q11EdgeS004G027082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F00LogY ^ 2) 0 5 q11EdgeS004G027082F00LogH1 q11EdgeS004G027082F00LogH0 q11EdgeS004G027082F00LogH1_exact hBridge32
theorem q11EdgeS004G027082F00LogP0_exact : (q11EdgeS004G027082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082F00LogP0 := by
  have hBridge1 : q11EdgeS004G027082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082F00LogP1_exact : (q11EdgeS004G027082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082F00LogP1 := by
  have hBridge1 : q11EdgeS004G027082F00LogP1 = N3.frac (442530599330947125625) (64435504923474945757561) := rfl
  have hBridge2 : q11EdgeS004G027082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt4 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge8 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge10 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (442530599330947125625 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 1 * 64435504923474945757561 := rfl
  have hBridge15 : (q11EdgeS004G027082F00LogP0 * (q11EdgeS004G027082F00LogY ^ 2)) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (442530599330947125625 : Int) * 64435504923474945757561 = (442530599330947125625 : Int) * 64435504923474945757561 := rfl
  have hBridge19 : (q11EdgeS004G027082F00LogP0 * (q11EdgeS004G027082F00LogY ^ 2)) = q11EdgeS004G027082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F00LogY ^ 2) 0 q11EdgeS004G027082F00LogP0 q11EdgeS004G027082F00LogP1 q11EdgeS004G027082F00LogP0_exact hBridge19
theorem q11EdgeS004G027082F00LogP2_exact : (q11EdgeS004G027082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082F00LogP2 := by
  have hBridge1 : q11EdgeS004G027082F00LogP2 = N3.frac (195833331344207260589844998709449531640625) (4151934294743163975328185133418231192188668721) := rfl
  have hBridge2 : q11EdgeS004G027082F00LogP1 = N3.frac (442530599330947125625) (64435504923474945757561) := rfl
  have hBridge3 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt4 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge8 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge10 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge9.trans hBridge8
  have hInt11 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4151934294743163975328185133418231192188668721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (442530599330947125625 : Int) * (442530599330947125625 : Int) * (4151934294743163975328185133418231192188668721 : Int) = (195833331344207260589844998709449531640625 : Int) * 64435504923474945757561 * 64435504923474945757561 := rfl
  have hBridge15 : (q11EdgeS004G027082F00LogP1 * (q11EdgeS004G027082F00LogY ^ 2)) = N3.frac (195833331344207260589844998709449531640625) (4151934294743163975328185133418231192188668721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4151934294743163975328185133418231192188668721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4151934294743163975328185133418231192188668721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195833331344207260589844998709449531640625 : Int) * 4151934294743163975328185133418231192188668721 = (195833331344207260589844998709449531640625 : Int) * 4151934294743163975328185133418231192188668721 := rfl
  have hBridge19 : (q11EdgeS004G027082F00LogP1 * (q11EdgeS004G027082F00LogY ^ 2)) = q11EdgeS004G027082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F00LogY ^ 2) 1 q11EdgeS004G027082F00LogP1 q11EdgeS004G027082F00LogP2 q11EdgeS004G027082F00LogP1_exact hBridge19
theorem q11EdgeS004G027082F00LogP3_exact : (q11EdgeS004G027082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082F00LogP3 := by
  have hBridge1 : q11EdgeS004G027082F00LogP3 = N3.frac (86662241488727992318906810982511472584369391006842334228515625) (267531982690867618931815811979214137004011702187834300934335409949481) := rfl
  have hBridge2 : q11EdgeS004G027082F00LogP2 = N3.frac (195833331344207260589844998709449531640625) (4151934294743163975328185133418231192188668721) := rfl
  have hBridge3 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt4 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge8 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge10 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge9.trans hBridge8
  have hInt11 : (4151934294743163975328185133418231192188668721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (267531982690867618931815811979214137004011702187834300934335409949481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195833331344207260589844998709449531640625 : Int) * (442530599330947125625 : Int) * (267531982690867618931815811979214137004011702187834300934335409949481 : Int) = (86662241488727992318906810982511472584369391006842334228515625 : Int) * 4151934294743163975328185133418231192188668721 * 64435504923474945757561 := rfl
  have hBridge15 : (q11EdgeS004G027082F00LogP2 * (q11EdgeS004G027082F00LogY ^ 2)) = N3.frac (86662241488727992318906810982511472584369391006842334228515625) (267531982690867618931815811979214137004011702187834300934335409949481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (267531982690867618931815811979214137004011702187834300934335409949481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (267531982690867618931815811979214137004011702187834300934335409949481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86662241488727992318906810982511472584369391006842334228515625 : Int) * 267531982690867618931815811979214137004011702187834300934335409949481 = (86662241488727992318906810982511472584369391006842334228515625 : Int) * 267531982690867618931815811979214137004011702187834300934335409949481 := rfl
  have hBridge19 : (q11EdgeS004G027082F00LogP2 * (q11EdgeS004G027082F00LogY ^ 2)) = q11EdgeS004G027082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F00LogY ^ 2) 2 q11EdgeS004G027082F00LogP2 q11EdgeS004G027082F00LogP3 q11EdgeS004G027082F00LogP2_exact hBridge19
theorem q11EdgeS004G027082F00LogP4_exact : (q11EdgeS004G027082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082F00LogP4 := by
  have hBridge1 : q11EdgeS004G027082F00LogP4 = N3.frac (38350693665370069909867379984689867924030418634906191521649417632602173004150390625) (17238558387864414427013216214665830425018978704158618149354342890708204938189486750283775841) := rfl
  have hBridge2 : q11EdgeS004G027082F00LogP3 = N3.frac (86662241488727992318906810982511472584369391006842334228515625) (267531982690867618931815811979214137004011702187834300934335409949481) := rfl
  have hBridge3 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt4 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge8 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge10 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge9.trans hBridge8
  have hInt11 : (267531982690867618931815811979214137004011702187834300934335409949481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17238558387864414427013216214665830425018978704158618149354342890708204938189486750283775841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86662241488727992318906810982511472584369391006842334228515625 : Int) * (442530599330947125625 : Int) * (17238558387864414427013216214665830425018978704158618149354342890708204938189486750283775841 : Int) = (38350693665370069909867379984689867924030418634906191521649417632602173004150390625 : Int) * 267531982690867618931815811979214137004011702187834300934335409949481 * 64435504923474945757561 := rfl
  have hBridge15 : (q11EdgeS004G027082F00LogP3 * (q11EdgeS004G027082F00LogY ^ 2)) = N3.frac (38350693665370069909867379984689867924030418634906191521649417632602173004150390625) (17238558387864414427013216214665830425018978704158618149354342890708204938189486750283775841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17238558387864414427013216214665830425018978704158618149354342890708204938189486750283775841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17238558387864414427013216214665830425018978704158618149354342890708204938189486750283775841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38350693665370069909867379984689867924030418634906191521649417632602173004150390625 : Int) * 17238558387864414427013216214665830425018978704158618149354342890708204938189486750283775841 = (38350693665370069909867379984689867924030418634906191521649417632602173004150390625 : Int) * 17238558387864414427013216214665830425018978704158618149354342890708204938189486750283775841 := rfl
  have hBridge19 : (q11EdgeS004G027082F00LogP3 * (q11EdgeS004G027082F00LogY ^ 2)) = q11EdgeS004G027082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F00LogY ^ 2) 3 q11EdgeS004G027082F00LogP3 q11EdgeS004G027082F00LogP4 q11EdgeS004G027082F00LogP3_exact hBridge19
theorem q11EdgeS004G027082F00LogP5_exact : (q11EdgeS004G027082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082F00LogP5 := by
  have hBridge1 : q11EdgeS004G027082F00LogP5 = N3.frac (16971355452493774428164607913761330312534835949244552155171878628562221272693183294217777347564697265625) (1110775213874847799441106112765154990868827136289916601784048051603710612478454347226920356814163265191531254883801) := rfl
  have hBridge2 : q11EdgeS004G027082F00LogP4 = N3.frac (38350693665370069909867379984689867924030418634906191521649417632602173004150390625) (17238558387864414427013216214665830425018978704158618149354342890708204938189486750283775841) := rfl
  have hBridge3 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt4 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge8 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge10 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge9.trans hBridge8
  have hInt11 : (17238558387864414427013216214665830425018978704158618149354342890708204938189486750283775841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1110775213874847799441106112765154990868827136289916601784048051603710612478454347226920356814163265191531254883801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38350693665370069909867379984689867924030418634906191521649417632602173004150390625 : Int) * (442530599330947125625 : Int) * (1110775213874847799441106112765154990868827136289916601784048051603710612478454347226920356814163265191531254883801 : Int) = (16971355452493774428164607913761330312534835949244552155171878628562221272693183294217777347564697265625 : Int) * 17238558387864414427013216214665830425018978704158618149354342890708204938189486750283775841 * 64435504923474945757561 := rfl
  have hBridge15 : (q11EdgeS004G027082F00LogP4 * (q11EdgeS004G027082F00LogY ^ 2)) = N3.frac (16971355452493774428164607913761330312534835949244552155171878628562221272693183294217777347564697265625) (1110775213874847799441106112765154990868827136289916601784048051603710612478454347226920356814163265191531254883801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1110775213874847799441106112765154990868827136289916601784048051603710612478454347226920356814163265191531254883801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1110775213874847799441106112765154990868827136289916601784048051603710612478454347226920356814163265191531254883801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16971355452493774428164607913761330312534835949244552155171878628562221272693183294217777347564697265625 : Int) * 1110775213874847799441106112765154990868827136289916601784048051603710612478454347226920356814163265191531254883801 = (16971355452493774428164607913761330312534835949244552155171878628562221272693183294217777347564697265625 : Int) * 1110775213874847799441106112765154990868827136289916601784048051603710612478454347226920356814163265191531254883801 := rfl
  have hBridge19 : (q11EdgeS004G027082F00LogP4 * (q11EdgeS004G027082F00LogY ^ 2)) = q11EdgeS004G027082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F00LogY ^ 2) 4 q11EdgeS004G027082F00LogP4 q11EdgeS004G027082F00LogP5 q11EdgeS004G027082F00LogP4_exact hBridge19
theorem q11EdgeS004G027082F00LogP6_exact : (q11EdgeS004G027082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082F00LogP6 := by
  have hBridge1 : q11EdgeS004G027082F00LogP6 = N3.frac (7510344099850607346429552295885146879657338310195512127798355323397470498529490903070024559819078768163466513156890869140625) (71573361762506691262196880963993667492117365417266688291340227447339288681416940679973172849361977098814781912454256282064718846972169361) := rfl
  have hBridge2 : q11EdgeS004G027082F00LogP5 = N3.frac (16971355452493774428164607913761330312534835949244552155171878628562221272693183294217777347564697265625) (1110775213874847799441106112765154990868827136289916601784048051603710612478454347226920356814163265191531254883801) := rfl
  have hBridge3 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hInt4 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge8 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge10 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge9.trans hBridge8
  have hInt11 : (1110775213874847799441106112765154990868827136289916601784048051603710612478454347226920356814163265191531254883801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (71573361762506691262196880963993667492117365417266688291340227447339288681416940679973172849361977098814781912454256282064718846972169361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16971355452493774428164607913761330312534835949244552155171878628562221272693183294217777347564697265625 : Int) * (442530599330947125625 : Int) * (71573361762506691262196880963993667492117365417266688291340227447339288681416940679973172849361977098814781912454256282064718846972169361 : Int) = (7510344099850607346429552295885146879657338310195512127798355323397470498529490903070024559819078768163466513156890869140625 : Int) * 1110775213874847799441106112765154990868827136289916601784048051603710612478454347226920356814163265191531254883801 * 64435504923474945757561 := rfl
  have hBridge15 : (q11EdgeS004G027082F00LogP5 * (q11EdgeS004G027082F00LogY ^ 2)) = N3.frac (7510344099850607346429552295885146879657338310195512127798355323397470498529490903070024559819078768163466513156890869140625) (71573361762506691262196880963993667492117365417266688291340227447339288681416940679973172849361977098814781912454256282064718846972169361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71573361762506691262196880963993667492117365417266688291340227447339288681416940679973172849361977098814781912454256282064718846972169361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71573361762506691262196880963993667492117365417266688291340227447339288681416940679973172849361977098814781912454256282064718846972169361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7510344099850607346429552295885146879657338310195512127798355323397470498529490903070024559819078768163466513156890869140625 : Int) * 71573361762506691262196880963993667492117365417266688291340227447339288681416940679973172849361977098814781912454256282064718846972169361 = (7510344099850607346429552295885146879657338310195512127798355323397470498529490903070024559819078768163466513156890869140625 : Int) * 71573361762506691262196880963993667492117365417266688291340227447339288681416940679973172849361977098814781912454256282064718846972169361 := rfl
  have hBridge19 : (q11EdgeS004G027082F00LogP5 * (q11EdgeS004G027082F00LogY ^ 2)) = q11EdgeS004G027082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F00LogY ^ 2) 5 q11EdgeS004G027082F00LogP5 q11EdgeS004G027082F00LogP6 q11EdgeS004G027082F00LogP5_exact hBridge19
def q11EdgeS004G027082F00LogPositive : QI := ⟨((525928317509 : Rat) / 274877906944), ((1051856635019 : Rat) / 549755813888)⟩
theorem q11EdgeS004G027082F00LogPositive_exact : logPos q11EdgeS004G027082F00LogArgument q11EdgeS004G027082F00LogK = q11EdgeS004G027082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082F00LogArgument q11EdgeS004G027082F00LogK q11EdgeS004G027082F00LogDown q11EdgeS004G027082F00LogUp q11EdgeS004G027082F00LogY q11EdgeS004G027082F00LogH0 q11EdgeS004G027082F00LogP6 q11EdgeS004G027082F00LogPositive
    q11EdgeS004G027082F00LogDown_exact q11EdgeS004G027082F00LogUp_exact q11EdgeS004G027082F00LogY_exact q11EdgeS004G027082F00LogH0_exact q11EdgeS004G027082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F00LogDown = N3.frac (116402542197) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G027082F00LogUp = N3.frac (931220337577) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082F00LogY = N3.frac (-21036411275) (253841495669) := rfl
  have hBridge7 : q11EdgeS004G027082F00LogH0 = N3.frac (70139702246089258616491955139212091364702080099107917348127098242159486428898721267454615138258463919775251987717588) (69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463) := rfl
  have hBridge8 : q11EdgeS004G027082F00LogP6 = N3.frac (7510344099850607346429552295885146879657338310195512127798355323397470498529490903070024559819078768163466513156890869140625) (71573361762506691262196880963993667492117365417266688291340227447339288681416940679973172849361977098814781912454256282064718846972169361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (116402542197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116402542196 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (253841495669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253841495668 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21036411275 : Int) * 1 < (0 : Int) * 253841495669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21036411274 rfl
  have hBridge16 : q11EdgeS004G027082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G027082F00LogY) = N3.frac (21036411275) (253841495669) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21036411275) (253841495669))
  have hInt18 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21036411275 : Int) * (70139702246089258616491955139212091364702080099107917348127098242159486428898721267454615138258463919775251987717588 : Int) * (17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747 : Int) = (-1475487623154774904616362266037315433400748974812826909943908989594396500661094545903764556445246034266140806380388429719004700 : Int) * 253841495669 * 69978838474115411364789685104204764424736109586264745912395027251033768586142623875295982479292285707066469057679463 := rfl
  have hBridge22 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogH0) = N3.frac (-1475487623154774904616362266037315433400748974812826909943908989594396500661094545903764556445246034266140806380388429719004700) (17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1475487623154774904616362266037315433400748974812826909943908989594396500661094545903764556445246034266140806380388429719004700 : Int) * (17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747 : Int) = (-2950975246309549809232724532074630866801497949625653819887817979188793001322189091807529112890492068532281612760776859438009400 : Int) * 1 * 17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogH0)) = N3.frac (-2950975246309549809232724532074630866801497949625653819887817979188793001322189091807529112890492068532281612760776859438009400) (17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (71573361762506691262196880963993667492117365417266688291340227447339288681416940679973172849361977098814781912454256282064718846972169361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18168289199853112476616469702646907091643736305206792433724213355779250973397439068398640070877506699142069647863436633184347371571388602613815997509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21036411275 : Int) * (7510344099850607346429552295885146879657338310195512127798355323397470498529490903070024559819078768163466513156890869140625 : Int) * (18168289199853112476616469702646907091643736305206792433724213355779250973397439068398640070877506699142069647863436633184347371571388602613815997509 : Int) = (157990687301227042198028464910360439924254699765086318779616562851574819701745653353352196764704980558707058000458554923534393310546875 : Int) * 253841495669 * 71573361762506691262196880963993667492117365417266688291340227447339288681416940679973172849361977098814781912454256282064718846972169361 := rfl
  have hBridge32 : ((-q11EdgeS004G027082F00LogY) * q11EdgeS004G027082F00LogP6) = N3.frac (157990687301227042198028464910360439924254699765086318779616562851574819701745653353352196764704980558707058000458554923534393310546875) (18168289199853112476616469702646907091643736305206792433724213355779250973397439068398640070877506699142069647863436633184347371571388602613815997509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (253841495669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21036411275 : Int) * (-21036411275 : Int) * (64435504923474945757561 : Int) = (442530599330947125625 : Int) * 253841495669 * 253841495669 := rfl
  have hBridge37 : (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) = N3.frac (442530599330947125625) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G027082F00LogY ^ 2) = (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogY) := pow_two q11EdgeS004G027082F00LogY
  have hBridge39 : (q11EdgeS004G027082F00LogY ^ 2) = N3.frac (442530599330947125625) (64435504923474945757561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 64435504923474945757561 - (442530599330947125625 : Int) * 1) * (64435504923474945757561 : Int) = (63992974324143998631936 : Int) * 1 * 64435504923474945757561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G027082F00LogY ^ 2)) = N3.frac (63992974324143998631936) (64435504923474945757561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18168289199853112476616469702646907091643736305206792433724213355779250973397439068398640070877506699142069647863436633184347371571388602613815997509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (64435504923474945757561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18043512899613400150182131696670346600274708793972887386297578912617266189334911359785546725784272438200623866920626834455223773618343477522290704384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (63992974324143998631936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (157990687301227042198028464910360439924254699765086318779616562851574819701745653353352196764704980558707058000458554923534393310546875 : Int) * 64435504923474945757561 * (18043512899613400150182131696670346600274708793972887386297578912617266189334911359785546725784272438200623866920626834455223773618343477522290704384 : Int) = (157990687301227042198028464910360439924254699765086318779616562851574819701745653353352196764704980558707058000458554923534393310546875 : Int) * 18168289199853112476616469702646907091643736305206792433724213355779250973397439068398640070877506699142069647863436633184347371571388602613815997509 * (63992974324143998631936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G027082F00LogY) * q11EdgeS004G027082F00LogP6) / ((1 : Rat) - (q11EdgeS004G027082F00LogY ^ 2))) = N3.frac (157990687301227042198028464910360439924254699765086318779616562851574819701745653353352196764704980558707058000458554923534393310546875) (18043512899613400150182131696670346600274708793972887386297578912617266189334911359785546725784272438200623866920626834455223773618343477522290704384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18043512899613400150182131696670346600274708793972887386297578912617266189334911359785546725784272438200623866920626834455223773618343477522290704384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9021756449806700075091065848335173300137354396986443693148789456308633094667455679892773362892136219100311933460313417227611886809171738761145352192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (157990687301227042198028464910360439924254699765086318779616562851574819701745653353352196764704980558707058000458554923534393310546875 : Int) * (9021756449806700075091065848335173300137354396986443693148789456308633094667455679892773362892136219100311933460313417227611886809171738761145352192 : Int) = (157990687301227042198028464910360439924254699765086318779616562851574819701745653353352196764704980558707058000458554923534393310546875 : Int) * 1 * 18043512899613400150182131696670346600274708793972887386297578912617266189334911359785546725784272438200623866920626834455223773618343477522290704384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G027082F00LogY) * q11EdgeS004G027082F00LogP6) / ((1 : Rat) - (q11EdgeS004G027082F00LogY ^ 2)))) = N3.frac (157990687301227042198028464910360439924254699765086318779616562851574819701745653353352196764704980558707058000458554923534393310546875) (9021756449806700075091065848335173300137354396986443693148789456308633094667455679892773362892136219100311933460313417227611886809171738761145352192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G027082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G027082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G027082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G027082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((931220337577 : Int) * 137438953472 - (116402542197 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G027082F00LogUp - q11EdgeS004G027082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (931220337576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (116402542197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (931220337576 : Int) = (1 : Int) * 1099511627776 * (116402542197 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G027082F00LogUp - q11EdgeS004G027082F00LogDown) / q11EdgeS004G027082F00LogDown) = N3.frac (1) (931220337576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9021756449806700075091065848335173300137354396986443693148789456308633094667455679892773362892136219100311933460313417227611886809171738761145352192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2950975246309549809232724532074630866801497949625653819887817979188793001322189091807529112890492068532281612760776859438009400 : Int) * 9021756449806700075091065848335173300137354396986443693148789456308633094667455679892773362892136219100311933460313417227611886809171738761145352192 - (157990687301227042198028464910360439924254699765086318779616562851574819701745653353352196764704980558707058000458554923534393310546875 : Int) * 17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747) * (189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032 : Int) = (-31473613861381906653862394922372546868674253384539196657464276762028934484512735557007999315297877539964170166423101452884698328265108476159372850775 : Int) * 17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747 * 9021756449806700075091065848335173300137354396986443693148789456308633094667455679892773362892136219100311933460313417227611886809171738761145352192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082F00LogY) * q11EdgeS004G027082F00LogP6) / ((1 : Rat) - (q11EdgeS004G027082F00LogY ^ 2))))) = N3.frac (-31473613861381906653862394922372546868674253384539196657464276762028934484512735557007999315297877539964170166423101452884698328265108476159372850775) (189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G027082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (90340082858057356632667724044341392184679242294652613428175248423805854314811977995752449331633978176644587804158488160028385936256697899810816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-31473613861381906653862394922372546868674253384539196657464276762028934484512735557007999315297877539964170166423101452884698328265108476159372850775 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032) * (90340082858057356632667724044341392184679242294652613428175248423805854314811977995752449331633978176644587804158488160028385936256697899810816000000000000000000000 : Int) = (172849132581799075893658585241773475866039748633362846640355640565204503459864321108087948545183296843671994265789381838681138116071556695576016499995642584886090941 : Int) * 189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082F00LogY) * q11EdgeS004G027082F00LogP6) / ((1 : Rat) - (q11EdgeS004G027082F00LogY ^ 2))))) + ((q11EdgeS004G027082F00LogK : Rat) * L2.lo)) = N3.frac (172849132581799075893658585241773475866039748633362846640355640565204503459864321108087948545183296843671994265789381838681138116071556695576016499995642584886090941) (90340082858057356632667724044341392184679242294652613428175248423805854314811977995752449331633978176644587804158488160028385936256697899810816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9021756449806700075091065848335173300137354396986443693148789456308633094667455679892773362892136219100311933460313417227611886809171738761145352192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2950975246309549809232724532074630866801497949625653819887817979188793001322189091807529112890492068532281612760776859438009400 : Int) * 9021756449806700075091065848335173300137354396986443693148789456308633094667455679892773362892136219100311933460313417227611886809171738761145352192 + (157990687301227042198028464910360439924254699765086318779616562851574819701745653353352196764704980558707058000458554923534393310546875 : Int) * 17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747) * (189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032 : Int) = (-31473613861375271044995743386600229673148018246062377960074143136640190588872969414580525997857036747700052557239635756448679068958320031640329882025 : Int) * 17763533023448817762561414230474867522410816438009731881408607763360425344332071111857241132610372624495423708000063918304745747 * 9021756449806700075091065848335173300137354396986443693148789456308633094667455679892773362892136219100311933460313417227611886809171738761145352192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F00LogY) * q11EdgeS004G027082F00LogP6) / ((1 : Rat) - (q11EdgeS004G027082F00LogY ^ 2))))) = N3.frac (-31473613861375271044995743386600229673148018246062377960074143136640190588872969414580525997857036747700052557239635756448679068958320031640329882025) (189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (931220337576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-31473613861375271044995743386600229673148018246062377960074143136640190588872969414580525997857036747700052557239635756448679068958320031640329882025 : Int) * 931220337576 + (1 : Int) * 189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032) * (189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032 : Int) = (-31473613861171820929270066924146722560317622079239212616933047110612514533522236790808377239485374858405792425152751667575283527371577368320436308393 : Int) * 189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032 * 931220337576 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F00LogY) * q11EdgeS004G027082F00LogP6) / ((1 : Rat) - (q11EdgeS004G027082F00LogY ^ 2))))) + ((q11EdgeS004G027082F00LogUp - q11EdgeS004G027082F00LogDown) / q11EdgeS004G027082F00LogDown)) = N3.frac (-31473613861171820929270066924146722560317622079239212616933047110612514533522236790808377239485374858405792425152751667575283527371577368320436308393) (189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G027082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (90340082858057356632667724044341392184679242294652613428175248423805854314811977995752449331633978176644587804158488160028385936256697899810816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-31473613861171820929270066924146722560317622079239212616933047110612514533522236790808377239485374858405792425152751667575283527371577368320436308393 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032) * (90340082858057356632667724044341392184679242294652613428175248423805854314811977995752449331633978176644587804158488160028385936256697899810816000000000000000000000 : Int) = (172849132581899252573823255544433295665981464090203886278131005907548103687057615872581445421316525331350342074213642153199463183926214275534110186695976094112867139 : Int) * 189456885445940701576912382815038639302884442336715317556124578582481294988016569277748240620734860601106550602666581761779849622992606513984052396032 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F00LogY) * q11EdgeS004G027082F00LogP6) / ((1 : Rat) - (q11EdgeS004G027082F00LogY ^ 2))))) + ((q11EdgeS004G027082F00LogUp - q11EdgeS004G027082F00LogDown) / q11EdgeS004G027082F00LogDown)) + ((q11EdgeS004G027082F00LogK : Rat) * L2.hi)) = N3.frac (172849132581899252573823255544433295665981464090203886278131005907548103687057615872581445421316525331350342074213642153199463183926214275534110186695976094112867139) (90340082858057356632667724044341392184679242294652613428175248423805854314811977995752449331633978176644587804158488160028385936256697899810816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (90340082858057356632667724044341392184679242294652613428175248423805854314811977995752449331633978176644587804158488160028385936256697899810816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2103713270036 : Int) * 90340082858057356632667724044341392184679242294652613428175248423805854314811977995752449331633978176644587804158488160028385936256697899810816000000000000000000000 ≤ (172849132581799075893658585241773475866039748633362846640355640565204503459864321108087948545183296843671994265789381838681138116071556695576016499995642584886090941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36508854253441523624511747750512511132249298738527131269911696467517165713273842074898947835550768554643328685805366484503936928672366734533899415210106080477577216 rfl
  have hInt115 : (172849132581799075893658585241773475866039748633362846640355640565204503459864321108087948545183296843671994265789381838681138116071556695576016499995642584886090941 : Int) * 1099511627776 < ((2103713270036 : Int)+1) * 90340082858057356632667724044341392184679242294652613428175248423805854314811977995752449331633978176644587804158488160028385936256697899810816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53831228604615833008155976293828881052429943556125482158263551956288688601538135920853501496083209622001259118353121675524449007584331165276916584789893919522422783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082F00LogY) * q11EdgeS004G027082F00LogP6) / ((1 : Rat) - (q11EdgeS004G027082F00LogY ^ 2))))) + ((q11EdgeS004G027082F00LogK : Rat) * L2.lo))) = N3.frac (2103713270036) 1099511627776 := root129_rdn_cert (2103713270036 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (90340082858057356632667724044341392184679242294652613428175248423805854314811977995752449331633978176644587804158488160028385936256697899810816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2103713270038 : Int)-1) * 90340082858057356632667724044341392184679242294652613428175248423805854314811977995752449331633978176644587804158488160028385936256697899810816000000000000000000000 < (172849132581899252573823255544433295665981464090203886278131005907548103687057615872581445421316525331350342074213642153199463183926214275534110186695976094112867139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56314196068436543195709074330921350824681023454403884835043832541214257699285182522763597633271748328839404906448199062455758915236132164515742467221118668310052863 rfl
  have hInt119 : (172849132581899252573823255544433295665981464090203886278131005907548103687057615872581445421316525331350342074213642153199463183926214275534110186695976094112867139 : Int) * 1099511627776 ≤ (2103713270038 : Int) * 90340082858057356632667724044341392184679242294652613428175248423805854314811977995752449331633978176644587804158488160028385936256697899810816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34025886789620813436958649713420041359998218840248728593131415882591596615526795472988851698362229847805182897710289097572627021020565735295073532778881331689947136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F00LogY) * q11EdgeS004G027082F00LogP6) / ((1 : Rat) - (q11EdgeS004G027082F00LogY ^ 2))))) + ((q11EdgeS004G027082F00LogUp - q11EdgeS004G027082F00LogDown) / q11EdgeS004G027082F00LogDown)) + ((q11EdgeS004G027082F00LogK : Rat) * L2.hi))) = N3.frac (2103713270038) 1099511627776 := root129_rup_cert (2103713270038 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G027082F00LogPositive.lo = N3.frac (525928317509) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G027082F00LogPositive.hi = N3.frac (1051856635019) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2103713270036 : Int) * 274877906944 = (525928317509 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082F00LogY) * q11EdgeS004G027082F00LogP6) / ((1 : Rat) - (q11EdgeS004G027082F00LogY ^ 2))))) + ((q11EdgeS004G027082F00LogK : Rat) * L2.lo))) = q11EdgeS004G027082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2103713270038 : Int) * 549755813888 = (1051856635019 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G027082F00LogY * q11EdgeS004G027082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F00LogY) * q11EdgeS004G027082F00LogP6) / ((1 : Rat) - (q11EdgeS004G027082F00LogY ^ 2))))) + ((q11EdgeS004G027082F00LogUp - q11EdgeS004G027082F00LogDown) / q11EdgeS004G027082F00LogDown)) + ((q11EdgeS004G027082F00LogK : Rat) * L2.hi))) = q11EdgeS004G027082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G027082F00LogValue : QI := ⟨((525928317509 : Rat) / 274877906944), ((1051856635019 : Rat) / 549755813888)⟩
theorem q11EdgeS004G027082F00LogValue_exact : logI q11EdgeS004G027082F00LogArgument = q11EdgeS004G027082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082F00LogArgument q11EdgeS004G027082F00LogK q11EdgeS004G027082F00LogPositive q11EdgeS004G027082F00LogValue q11EdgeS004G027082F00LogK_exact q11EdgeS004G027082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F00LogArgument = N3.frac (250742524144814475347839979505360179474080201) (37007127871676469940066328070505530025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt7 : (0 : Int) * 37007127871676469940066328070505530025000000 < (250742524144814475347839979505360179474080201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250742524144814475347839979505360179474080200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082F00LogPositive.lo = N3.frac (525928317509) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G027082F00LogPositive.hi = N3.frac (1051856635019) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G027082F00LogValue.lo = N3.frac (525928317509) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G027082F00LogValue.hi = N3.frac (1051856635019) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (525928317509 : Int) * 274877906944 = (525928317509 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G027082F00LogPositive.lo = q11EdgeS004G027082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1051856635019 : Int) * 549755813888 = (1051856635019 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G027082F00LogPositive.hi = q11EdgeS004G027082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082F00AtanMagnitude : Rat := ((14910955273652021035101 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082F00AtanReduced : Rat := ((5329722035150000000000 : Rat) / 14910955273652021035101)
def q11EdgeS004G027082F00AtanRatio : Rat := ((6407932866947978964899 : Rat) / 64973543129758084140404)
def q11EdgeS004G027082F00AtanDown : Rat := ((27109483175 : Rat) / 274877906944)
def q11EdgeS004G027082F00AtanUp : Rat := ((108437932701 : Rat) / 1099511627776)
def q11EdgeS004G027082F00AtanIndex : Nat := 1
theorem q11EdgeS004G027082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082F00AtanArgument = q11EdgeS004G027082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082F00AtanArgument = N3.frac (14910955273652021035101) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (0 : Int) * 5329722035150000000000 ≤ (14910955273652021035101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14910955273652021035101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082F00AtanMagnitude = N3.frac (14910955273652021035101) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14910955273652021035101 : Int) * 5329722035150000000000 = (14910955273652021035101 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082F00AtanArgument = q11EdgeS004G027082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082F00AtanMagnitude = q11EdgeS004G027082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G027082F00AtanMagnitude = N3.frac (14910955273652021035101) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (1 : Int) * 5329722035150000000000 < (14910955273652021035101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9581233238502021035100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14910955273652021035101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14910955273652021035101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5329722035150000000000 * (14910955273652021035101 : Int) = (5329722035150000000000 : Int) * 1 * (14910955273652021035101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082F00AtanMagnitude) = N3.frac (5329722035150000000000) (14910955273652021035101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082F00AtanReduced = N3.frac (5329722035150000000000) (14910955273652021035101) := rfl
  have hInt14 : (14910955273652021035101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14910955273652021035101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5329722035150000000000 : Int) * 14910955273652021035101 = (5329722035150000000000 : Int) * 14910955273652021035101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082F00AtanMagnitude) = q11EdgeS004G027082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082F00AtanIndex_exact : atIdx q11EdgeS004G027082F00AtanReduced = q11EdgeS004G027082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G027082F00AtanReduced = N3.frac (5329722035150000000000) (14910955273652021035101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14910955273652021035101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14910955273652021035100 rfl
  have hInt12 : (1 : Int) * 14910955273652021035101 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27726821007547978964899 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14910955273652021035101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14910955273652021035100 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5329722035150000000000 : Int) * 8 < (3 : Int) * 14910955273652021035101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095089539756063105302 rfl
  have hBridge25 : q11EdgeS004G027082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G027082F00AtanIndex]
theorem q11EdgeS004G027082F00AtanRatio_exact : (q11EdgeS004G027082F00AtanReduced - (q11EdgeS004G027082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082F00AtanReduced * ((q11EdgeS004G027082F00AtanIndex : Rat) / 4)) = q11EdgeS004G027082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G027082F00AtanReduced = N3.frac (5329722035150000000000) (14910955273652021035101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G027082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G027082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G027082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14910955273652021035101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59643821094608084140404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5329722035150000000000 : Int) * 4 - (1 : Int) * 14910955273652021035101) * (59643821094608084140404 : Int) = (6407932866947978964899 : Int) * 14910955273652021035101 * 4 := rfl
  have hBridge16 : (q11EdgeS004G027082F00AtanReduced - ((q11EdgeS004G027082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (6407932866947978964899) (59643821094608084140404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14910955273652021035101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14910955273652021035101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5329722035150000000000 : Int) * (1 : Int) * (14910955273652021035101 : Int) = (1332430508787500000000 : Int) * 14910955273652021035101 * 4 := rfl
  have hBridge22 : (q11EdgeS004G027082F00AtanReduced * ((q11EdgeS004G027082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1332430508787500000000) (14910955273652021035101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14910955273652021035101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14910955273652021035101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14910955273652021035101 + (1332430508787500000000 : Int) * 1) * (14910955273652021035101 : Int) = (16243385782439521035101 : Int) * 1 * 14910955273652021035101 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082F00AtanReduced * ((q11EdgeS004G027082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16243385782439521035101) (14910955273652021035101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59643821094608084140404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14910955273652021035101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64973543129758084140404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16243385782439521035101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6407932866947978964899 : Int) * 14910955273652021035101 * (64973543129758084140404 : Int) = (6407932866947978964899 : Int) * 59643821094608084140404 * (16243385782439521035101 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082F00AtanReduced - ((q11EdgeS004G027082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082F00AtanReduced * ((q11EdgeS004G027082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6407932866947978964899) (64973543129758084140404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082F00AtanRatio = N3.frac (6407932866947978964899) (64973543129758084140404) := rfl
  have hInt35 : (64973543129758084140404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (64973543129758084140404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6407932866947978964899 : Int) * 64973543129758084140404 = (6407932866947978964899 : Int) * 64973543129758084140404 := rfl
  have hBridge38 : ((q11EdgeS004G027082F00AtanReduced - ((q11EdgeS004G027082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082F00AtanReduced * ((q11EdgeS004G027082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082F00AtanDown_exact : rdn q11EdgeS004G027082F00AtanRatio = q11EdgeS004G027082F00AtanDown := by
  have hBridge1 : q11EdgeS004G027082F00AtanRatio = N3.frac (6407932866947978964899) (64973543129758084140404) := rfl
  have hInt2 : 0 < (64973543129758084140404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (108437932700 : Int) * 64973543129758084140404 ≤ (6407932866947978964899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32048285511440754623824 rfl
  have hInt4 : (6407932866947978964899 : Int) * 1099511627776 < ((108437932700 : Int)+1) * 64973543129758084140404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32925257618317329516579 rfl
  have hBridge5 : (rdn q11EdgeS004G027082F00AtanRatio) = N3.frac (108437932700) 1099511627776 := root129_rdn_cert (108437932700 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108437932700 : Int) * 274877906944 = (27109483175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082F00AtanRatio) = q11EdgeS004G027082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082F00AtanUp_exact : rup q11EdgeS004G027082F00AtanRatio = q11EdgeS004G027082F00AtanUp := by
  have hBridge1 : q11EdgeS004G027082F00AtanRatio = N3.frac (6407932866947978964899) (64973543129758084140404) := rfl
  have hInt2 : 0 < (64973543129758084140404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((108437932701 : Int)-1) * 64973543129758084140404 < (6407932866947978964899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32048285511440754623823 rfl
  have hInt4 : (6407932866947978964899 : Int) * 1099511627776 ≤ (108437932701 : Int) * 64973543129758084140404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32925257618317329516580 rfl
  have hBridge5 : (rup q11EdgeS004G027082F00AtanRatio) = N3.frac (108437932701) 1099511627776 := root129_rup_cert (108437932701 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082F00AtanUp = N3.frac (108437932701) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108437932701 : Int) * 1099511627776 = (108437932701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082F00AtanRatio) = q11EdgeS004G027082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082F00AtanH0 : Rat := ((1701098303296972013913643610087574182980339734252502527513294848152594555569627599373431850215448587401166560404564593 : Rat) / (693 * 2 ^ 380))
def q11EdgeS004G027082F00AtanH1 : Rat := ((7485249495726872334919973371063748172471846644329830086541638974189352971255549907641775507071 : Rat) / (693 * 2 ^ 304))
def q11EdgeS004G027082F00AtanH2 : Rat := ((296870616371760266542097954332103130582203702964552401644998692940210133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G027082F00AtanH3 : Rat := ((560948357868947345929659290867534996759692592479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G027082F00AtanH4 : Rat := ((824522184282917084884871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G027082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082F00AtanP1 : Rat := ((734924078015608080625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G027082F00AtanP2 : Rat := ((540113400447091592525599189680796500390625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G027082F00AtanP3 : Rat := ((396942342847453709919248792496605681884179257761064718994140625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G027082F00AtanP4 : Rat := ((291722485342520320500722822858556246281012660318456204672185241350372265777587890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G027082F00AtanP5 : Rat := ((214393878576773488811609656825957895899168097153920014610981233362684781325296427779563488864898681640625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G027082F00AtanP6 : Rat := ((157563223545225485422048283604447652070284227199908663354528128227223325620811819195975005293306846829661483824253082275390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G027082F00AtanH6_exact : hsum (-q11EdgeS004G027082F00AtanDown ^ 2) 6 0 = q11EdgeS004G027082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge8 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (-734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082F00AtanH5_exact : hsum (-q11EdgeS004G027082F00AtanDown ^ 2) 5 1 = q11EdgeS004G027082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge8 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (-734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-734924078015608080625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH6)) = q11EdgeS004G027082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F00AtanDown ^ 2) 5 0 q11EdgeS004G027082F00AtanH6 q11EdgeS004G027082F00AtanH5 q11EdgeS004G027082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_398f2d825d04aab4 : q11EdgeS004G027082F00AtanH4 = N3.frac (824522184282917084884871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanH4_exact : hsum (-q11EdgeS004G027082F00AtanDown ^ 2) 4 2 = q11EdgeS004G027082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge8 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (-734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F00AtanH4 = N3.frac (824522184282917084884871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_398f2d825d04aab4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-734924078015608080625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-734924078015608080625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH5) = N3.frac (-734924078015608080625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-734924078015608080625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824522184282917084884871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH5)) = N3.frac (824522184282917084884871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824522184282917084884871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824522184282917084884871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH5)) = q11EdgeS004G027082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F00AtanDown ^ 2) 4 1 q11EdgeS004G027082F00AtanH5 q11EdgeS004G027082F00AtanH4 q11EdgeS004G027082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_62814a94cc6a55fd : q11EdgeS004G027082F00AtanH3 = N3.frac (560948357868947345929659290867534996759692592479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanH3_exact : hsum (-q11EdgeS004G027082F00AtanDown ^ 2) 3 3 = q11EdgeS004G027082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge8 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (-734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F00AtanH3 = N3.frac (560948357868947345929659290867534996759692592479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_62814a94cc6a55fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F00AtanH4 = N3.frac (824522184282917084884871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_398f2d825d04aab4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-734924078015608080625 : Int) * (824522184282917084884871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-605961206087538138488850433495011035410724375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH4) = N3.frac (-605961206087538138488850433495011035410724375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-605961206087538138488850433495011035410724375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560948357868947345929659290867534996759692592479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH4)) = N3.frac (560948357868947345929659290867534996759692592479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560948357868947345929659290867534996759692592479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560948357868947345929659290867534996759692592479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH4)) = q11EdgeS004G027082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F00AtanDown ^ 2) 3 2 q11EdgeS004G027082F00AtanH4 q11EdgeS004G027082F00AtanH3 q11EdgeS004G027082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9f715262e0ea4847 : q11EdgeS004G027082F00AtanH2 = N3.frac (296870616371760266542097954332103130582203702964552401644998692940210133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanH2_exact : hsum (-q11EdgeS004G027082F00AtanDown ^ 2) 2 4 = q11EdgeS004G027082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge8 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (-734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F00AtanH2 = N3.frac (296870616371760266542097954332103130582203702964552401644998692940210133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9f715262e0ea4847
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F00AtanH3 = N3.frac (560948357868947345929659290867534996759692592479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_62814a94cc6a55fd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-734924078015608080625 : Int) * (560948357868947345929659290867534996759692592479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-412254454721205500233981790554106865416990878515493205095627500619375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH3) = N3.frac (-412254454721205500233981790554106865416990878515493205095627500619375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-412254454721205500233981790554106865416990878515493205095627500619375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296870616371760266542097954332103130582203702964552401644998692940210133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH3)) = N3.frac (296870616371760266542097954332103130582203702964552401644998692940210133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296870616371760266542097954332103130582203702964552401644998692940210133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296870616371760266542097954332103130582203702964552401644998692940210133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH3)) = q11EdgeS004G027082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F00AtanDown ^ 2) 2 3 q11EdgeS004G027082F00AtanH3 q11EdgeS004G027082F00AtanH2 q11EdgeS004G027082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_00bfe8c40d6bf541 : q11EdgeS004G027082F00AtanH1 = N3.frac (7485249495726872334919973371063748172471846644329830086541638974189352971255549907641775507071) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanH1_exact : hsum (-q11EdgeS004G027082F00AtanDown ^ 2) 1 5 = q11EdgeS004G027082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge8 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (-734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F00AtanH1 = N3.frac (7485249495726872334919973371063748172471846644329830086541638974189352971255549907641775507071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_00bfe8c40d6bf541
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F00AtanH2 = N3.frac (296870616371760266542097954332103130582203702964552401644998692940210133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9f715262e0ea4847
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-734924078015608080625 : Int) * (296870616371760266542097954332103130582203702964552401644998692940210133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-43635472805388239928201893297313510774380538659470295809536126624440312669742558412061194625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH2) = N3.frac (-43635472805388239928201893297313510774380538659470295809536126624440312669742558412061194625) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-43635472805388239928201893297313510774380538659470295809536126624440312669742558412061194625 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7485249495726872334919973371063748172471846644329830086541638974189352971255549907641775507071 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH2)) = N3.frac (7485249495726872334919973371063748172471846644329830086541638974189352971255549907641775507071) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7485249495726872334919973371063748172471846644329830086541638974189352971255549907641775507071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7485249495726872334919973371063748172471846644329830086541638974189352971255549907641775507071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH2)) = q11EdgeS004G027082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F00AtanDown ^ 2) 1 4 q11EdgeS004G027082F00AtanH2 q11EdgeS004G027082F00AtanH1 q11EdgeS004G027082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f1db84d07bd545cd : q11EdgeS004G027082F00AtanH0 = N3.frac (1701098303296972013913643610087574182980339734252502527513294848152594555569627599373431850215448587401166560404564593) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanH0_exact : hsum (-q11EdgeS004G027082F00AtanDown ^ 2) 0 6 = q11EdgeS004G027082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge8 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (-734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F00AtanH0 = N3.frac (1701098303296972013913643610087574182980339734252502527513294848152594555569627599373431850215448587401166560404564593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f1db84d07bd545cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F00AtanH1 = N3.frac (7485249495726872334919973371063748172471846644329830086541638974189352971255549907641775507071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_00bfe8c40d6bf541
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-734924078015608080625 : Int) * (7485249495726872334919973371063748172471846644329830086541638974189352971255549907641775507071 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-5501090084363866968192314249896089952176472899532131292215609918798268658345335233448556949254321291270514425599375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH1) = N3.frac (-5501090084363866968192314249896089952176472899532131292215609918798268658345335233448556949254321291270514425599375) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-5501090084363866968192314249896089952176472899532131292215609918798268658345335233448556949254321291270514425599375 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1701098303296972013913643610087574182980339734252502527513294848152594555569627599373431850215448587401166560404564593 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH1)) = N3.frac (1701098303296972013913643610087574182980339734252502527513294848152594555569627599373431850215448587401166560404564593) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1701098303296972013913643610087574182980339734252502527513294848152594555569627599373431850215448587401166560404564593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1701098303296972013913643610087574182980339734252502527513294848152594555569627599373431850215448587401166560404564593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082F00AtanDown ^ 2)) * q11EdgeS004G027082F00AtanH1)) = q11EdgeS004G027082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F00AtanDown ^ 2) 0 5 q11EdgeS004G027082F00AtanH1 q11EdgeS004G027082F00AtanH0 q11EdgeS004G027082F00AtanH1_exact hBridge33
theorem q11EdgeS004G027082F00AtanP0_exact : (q11EdgeS004G027082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G027082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_89b6fd15809ee0c5 : q11EdgeS004G027082F00AtanP1 = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanP1_exact : (q11EdgeS004G027082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G027082F00AtanP1 = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_89b6fd15809ee0c5
  have hBridge2 : q11EdgeS004G027082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge10 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (734924078015608080625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F00AtanP0 * (q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (734924078015608080625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (734924078015608080625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F00AtanP0 * (q11EdgeS004G027082F00AtanDown ^ 2)) = q11EdgeS004G027082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F00AtanDown ^ 2) 0 q11EdgeS004G027082F00AtanP0 q11EdgeS004G027082F00AtanP1 q11EdgeS004G027082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_93ac2a6414e99499 : q11EdgeS004G027082F00AtanP2 = N3.frac (540113400447091592525599189680796500390625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanP2_exact : (q11EdgeS004G027082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G027082F00AtanP2 = N3.frac (540113400447091592525599189680796500390625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_93ac2a6414e99499
  have hBridge2 : q11EdgeS004G027082F00AtanP1 = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_89b6fd15809ee0c5
  have hBridge3 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge10 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (734924078015608080625 : Int) * (734924078015608080625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (540113400447091592525599189680796500390625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F00AtanP1 * (q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (540113400447091592525599189680796500390625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (540113400447091592525599189680796500390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (540113400447091592525599189680796500390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F00AtanP1 * (q11EdgeS004G027082F00AtanDown ^ 2)) = q11EdgeS004G027082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F00AtanDown ^ 2) 1 q11EdgeS004G027082F00AtanP1 q11EdgeS004G027082F00AtanP2 q11EdgeS004G027082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3d049f89490e3937 : q11EdgeS004G027082F00AtanP3 = N3.frac (396942342847453709919248792496605681884179257761064718994140625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanP3_exact : (q11EdgeS004G027082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G027082F00AtanP3 = N3.frac (396942342847453709919248792496605681884179257761064718994140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3d049f89490e3937
  have hBridge2 : q11EdgeS004G027082F00AtanP2 = N3.frac (540113400447091592525599189680796500390625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_93ac2a6414e99499
  have hBridge3 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge10 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (540113400447091592525599189680796500390625 : Int) * (734924078015608080625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (396942342847453709919248792496605681884179257761064718994140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F00AtanP2 * (q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (396942342847453709919248792496605681884179257761064718994140625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (396942342847453709919248792496605681884179257761064718994140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (396942342847453709919248792496605681884179257761064718994140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F00AtanP2 * (q11EdgeS004G027082F00AtanDown ^ 2)) = q11EdgeS004G027082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F00AtanDown ^ 2) 2 q11EdgeS004G027082F00AtanP2 q11EdgeS004G027082F00AtanP3 q11EdgeS004G027082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_888a7b2101402642 : q11EdgeS004G027082F00AtanP4 = N3.frac (291722485342520320500722822858556246281012660318456204672185241350372265777587890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanP4_exact : (q11EdgeS004G027082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G027082F00AtanP4 = N3.frac (291722485342520320500722822858556246281012660318456204672185241350372265777587890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_888a7b2101402642
  have hBridge2 : q11EdgeS004G027082F00AtanP3 = N3.frac (396942342847453709919248792496605681884179257761064718994140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3d049f89490e3937
  have hBridge3 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge10 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (396942342847453709919248792496605681884179257761064718994140625 : Int) * (734924078015608080625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (291722485342520320500722822858556246281012660318456204672185241350372265777587890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F00AtanP3 * (q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (291722485342520320500722822858556246281012660318456204672185241350372265777587890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291722485342520320500722822858556246281012660318456204672185241350372265777587890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (291722485342520320500722822858556246281012660318456204672185241350372265777587890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F00AtanP3 * (q11EdgeS004G027082F00AtanDown ^ 2)) = q11EdgeS004G027082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F00AtanDown ^ 2) 3 q11EdgeS004G027082F00AtanP3 q11EdgeS004G027082F00AtanP4 q11EdgeS004G027082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_26beb746dc69822c : q11EdgeS004G027082F00AtanP5 = N3.frac (214393878576773488811609656825957895899168097153920014610981233362684781325296427779563488864898681640625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanP5_exact : (q11EdgeS004G027082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G027082F00AtanP5 = N3.frac (214393878576773488811609656825957895899168097153920014610981233362684781325296427779563488864898681640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_26beb746dc69822c
  have hBridge2 : q11EdgeS004G027082F00AtanP4 = N3.frac (291722485342520320500722822858556246281012660318456204672185241350372265777587890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_888a7b2101402642
  have hBridge3 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge10 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (291722485342520320500722822858556246281012660318456204672185241350372265777587890625 : Int) * (734924078015608080625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (214393878576773488811609656825957895899168097153920014610981233362684781325296427779563488864898681640625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F00AtanP4 * (q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (214393878576773488811609656825957895899168097153920014610981233362684781325296427779563488864898681640625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214393878576773488811609656825957895899168097153920014610981233362684781325296427779563488864898681640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (214393878576773488811609656825957895899168097153920014610981233362684781325296427779563488864898681640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F00AtanP4 * (q11EdgeS004G027082F00AtanDown ^ 2)) = q11EdgeS004G027082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F00AtanDown ^ 2) 4 q11EdgeS004G027082F00AtanP4 q11EdgeS004G027082F00AtanP5 q11EdgeS004G027082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fafe209858590498 : q11EdgeS004G027082F00AtanP6 = N3.frac (157563223545225485422048283604447652070284227199908663354528128227223325620811819195975005293306846829661483824253082275390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanP6_exact : (q11EdgeS004G027082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G027082F00AtanP6 = N3.frac (157563223545225485422048283604447652070284227199908663354528128227223325620811819195975005293306846829661483824253082275390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fafe209858590498
  have hBridge2 : q11EdgeS004G027082F00AtanP5 = N3.frac (214393878576773488811609656825957895899168097153920014610981233362684781325296427779563488864898681640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_26beb746dc69822c
  have hBridge3 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27109483175 : Int) * (27109483175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (734924078015608080625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F00AtanDown ^ 2) = (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanDown) := pow_two q11EdgeS004G027082F00AtanDown
  have hBridge10 : (q11EdgeS004G027082F00AtanDown ^ 2) = N3.frac (734924078015608080625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214393878576773488811609656825957895899168097153920014610981233362684781325296427779563488864898681640625 : Int) * (734924078015608080625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (157563223545225485422048283604447652070284227199908663354528128227223325620811819195975005293306846829661483824253082275390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F00AtanP5 * (q11EdgeS004G027082F00AtanDown ^ 2)) = N3.frac (157563223545225485422048283604447652070284227199908663354528128227223325620811819195975005293306846829661483824253082275390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157563223545225485422048283604447652070284227199908663354528128227223325620811819195975005293306846829661483824253082275390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (157563223545225485422048283604447652070284227199908663354528128227223325620811819195975005293306846829661483824253082275390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F00AtanP5 * (q11EdgeS004G027082F00AtanDown ^ 2)) = q11EdgeS004G027082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F00AtanDown ^ 2) 5 q11EdgeS004G027082F00AtanP5 q11EdgeS004G027082F00AtanP6 q11EdgeS004G027082F00AtanP5_exact hBridge19
def q11EdgeS004G027082F00AtanSeries : QI := ⟨((45297441447588219668493651571117655202862990701585251540721766874373471882242065763513962915391749296971781943682050616984145469606288816701628753869325 : Rat) / (9009 * 2 ^ 494)), ((45297441448013217672968084912693023619565544393127585789007612880859586773947046894202751969428546743265256026194090868621937262711463280881125342610931 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS004G027082F00AtanShifted : QI := ⟨((75425588678349897333525452014616684213190763188628175165041132199972307996116946555576724728425470159920398032865805912792877979118567283569353714092682158485103715441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((75425588678552552174660474698310869998267240479438440359032000535939932887264178136150332994257346428103607793384913472178500652103625882288383276326864419505308687247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G027082F00AtanPositive : QI := ⟨((269705763544314712125521519559040863104075734867781362942775974140439884154262581318585869181656216219696194420490336962849414817598440530385563521202221218771699246193 : Rat) / (4295825958251953125 * 2 ^ 494)), ((269705763544517366967755129457180235374016150027466887326160948752472693619553959190146390494168845162553772840482061677242025022711341014482135693315103017382699850639 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G027082F00AtanValue : QI := ⟨((674831773017 : Rat) / 549755813888), ((337415886509 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b59628a4cc5c56ee : q11EdgeS004G027082F00AtanSeries.lo = N3.frac (45297441447588219668493651571117655202862990701585251540721766874373471882242065763513962915391749296971781943682050616984145469606288816701628753869325) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7df77910c1beb1b : q11EdgeS004G027082F00AtanSeries.hi = N3.frac (45297441448013217672968084912693023619565544393127585789007612880859586773947046894202751969428546743265256026194090868621937262711463280881125342610931) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanSeries_exact : atser q11EdgeS004G027082F00AtanRatio = q11EdgeS004G027082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082F00AtanRatio q11EdgeS004G027082F00AtanDown q11EdgeS004G027082F00AtanUp q11EdgeS004G027082F00AtanH0 q11EdgeS004G027082F00AtanP6 q11EdgeS004G027082F00AtanSeries
    q11EdgeS004G027082F00AtanDown_exact q11EdgeS004G027082F00AtanUp_exact q11EdgeS004G027082F00AtanH0_exact q11EdgeS004G027082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F00AtanDown = N3.frac (27109483175) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G027082F00AtanUp = N3.frac (108437932701) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082F00AtanH0 = N3.frac (1701098303296972013913643610087574182980339734252502527513294848152594555569627599373431850215448587401166560404564593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f1db84d07bd545cd
  have hBridge7 : q11EdgeS004G027082F00AtanP6 = N3.frac (157563223545225485422048283604447652070284227199908663354528128227223325620811819195975005293306846829661483824253082275390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fafe209858590498
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (27109483175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27109483175 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G027082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (27109483175 : Int) * (1701098303296972013913643610087574182980339734252502527513294848152594555569627599373431850215448587401166560404564593 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (46115895832250309839637787350615352590069891381502188471266641274806941936811421946229691285424823605229441844660165027134222775 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanH0) = N3.frac (46115895832250309839637787350615352590069891381502188471266641274806941936811421946229691285424823605229441844660165027134222775) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27109483175 : Int) * (157563223545225485422048283604447652070284227199908663354528128227223325620811819195975005293306846829661483824253082275390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4271457557698054148630225718412401978967624174743801270746319352240153322884944442334426433719437904241010086679123590886592864990234375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanP6) = N3.frac (4271457557698054148630225718412401978967624174743801270746319352240153322884944442334426433719437904241010086679123590886592864990234375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4271457557698054148630225718412401978967624174743801270746319352240153322884944442334426433719437904241010086679123590886592864990234375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4271457557698054148630225718412401978967624174743801270746319352240153322884944442334426433719437904241010086679123590886592864990234375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanP6) / (13 : Rat)) = N3.frac (4271457557698054148630225718412401978967624174743801270746319352240153322884944442334426433719437904241010086679123590886592864990234375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((46115895832250309839637787350615352590069891381502188471266641274806941936811421946229691285424823605229441844660165027134222775 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4271457557698054148630225718412401978967624174743801270746319352240153322884944442334426433719437904241010086679123590886592864990234375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (45297441447588219668493651571117655202862990701585251540721766874373471882242065763513962915391749296971781943682050616984145469606288816701628753869325 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanH0) - ((q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanP6) / (13 : Rat))) = N3.frac (45297441447588219668493651571117655202862990701585251540721766874373471882242065763513962915391749296971781943682050616984145469606288816701628753869325) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((46115895832250309839637787350615352590069891381502188471266641274806941936811421946229691285424823605229441844660165027134222775 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4271457557698054148630225718412401978967624174743801270746319352240153322884944442334426433719437904241010086679123590886592864990234375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (45297441447594139908668621074167656695708710290728100667827961782934726280864270616019481448388824812008917084617328656964282734903257634412505218713075 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanH0) + ((q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanP6) / (13 : Rat))) = N3.frac (45297441447594139908668621074167656695708710290728100667827961782934726280864270616019481448388824812008917084617328656964282734903257634412505218713075) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((108437932701 : Int) * 274877906944 - (27109483175 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G027082F00AtanUp - q11EdgeS004G027082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((45297441447594139908668621074167656695708710290728100667827961782934726280864270616019481448388824812008917084617328656964282734903257634412505218713075 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (45297441448013217672968084912693023619565544393127585789007612880859586773947046894202751969428546743265256026194090868621937262711463280881125342610931 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanH0) + ((q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G027082F00AtanUp - q11EdgeS004G027082F00AtanDown)) = N3.frac (45297441448013217672968084912693023619565544393127585789007612880859586773947046894202751969428546743265256026194090868621937262711463280881125342610931) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G027082F00AtanSeries.lo = N3.frac (45297441447588219668493651571117655202862990701585251540721766874373471882242065763513962915391749296971781943682050616984145469606288816701628753869325) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b59628a4cc5c56ee
  have hBridge52 : q11EdgeS004G027082F00AtanSeries.hi = N3.frac (45297441448013217672968084912693023619565544393127585789007612880859586773947046894202751969428546743265256026194090868621937262711463280881125342610931) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a7df77910c1beb1b
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (45297441447588219668493651571117655202862990701585251540721766874373471882242065763513962915391749296971781943682050616984145469606288816701628753869325 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (45297441447588219668493651571117655202862990701585251540721766874373471882242065763513962915391749296971781943682050616984145469606288816701628753869325 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanH0) - ((q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanP6) / (13 : Rat))) = q11EdgeS004G027082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (45297441448013217672968084912693023619565544393127585789007612880859586773947046894202751969428546743265256026194090868621937262711463280881125342610931 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (45297441448013217672968084912693023619565544393127585789007612880859586773947046894202751969428546743265256026194090868621937262711463280881125342610931 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanH0) + ((q11EdgeS004G027082F00AtanDown * q11EdgeS004G027082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G027082F00AtanUp - q11EdgeS004G027082F00AtanDown)) = q11EdgeS004G027082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c737f2d0f1443a4e : q11EdgeS004G027082F00AtanShifted.lo = N3.frac (75425588678349897333525452014616684213190763188628175165041132199972307996116946555576724728425470159920398032865805912792877979118567283569353714092682158485103715441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d88d0a99631e7a7 : q11EdgeS004G027082F00AtanShifted.hi = N3.frac (75425588678552552174660474698310869998267240479438440359032000535939932887264178136150332994257346428103607793384913472178500652103625882288383276326864419505308687247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanShifted_exact : atanS q11EdgeS004G027082F00AtanReduced = q11EdgeS004G027082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082F00AtanReduced q11EdgeS004G027082F00AtanRatio q11EdgeS004G027082F00AtanIndex q11EdgeS004G027082F00AtanSeries q11EdgeS004G027082F00AtanShifted
    q11EdgeS004G027082F00AtanIndex_exact q11EdgeS004G027082F00AtanRatio_exact q11EdgeS004G027082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082F00AtanSeries.lo = N3.frac (45297441447588219668493651571117655202862990701585251540721766874373471882242065763513962915391749296971781943682050616984145469606288816701628753869325) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b59628a4cc5c56ee
  have hBridge9 : q11EdgeS004G027082F00AtanSeries.hi = N3.frac (45297441448013217672968084912693023619565544393127585789007612880859586773947046894202751969428546743265256026194090868621937262711463280881125342610931) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a7df77910c1beb1b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (45297441447588219668493651571117655202862990701585251540721766874373471882242065763513962915391749296971781943682050616984145469606288816701628753869325 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (75425588678349897333525452014616684213190763188628175165041132199972307996116946555576724728425470159920398032865805912792877979118567283569353714092682158485103715441 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G027082F00AtanSeries.lo) = N3.frac (75425588678349897333525452014616684213190763188628175165041132199972307996116946555576724728425470159920398032865805912792877979118567283569353714092682158485103715441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (45297441448013217672968084912693023619565544393127585789007612880859586773947046894202751969428546743265256026194090868621937262711463280881125342610931 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (75425588678552552174660474698310869998267240479438440359032000535939932887264178136150332994257346428103607793384913472178500652103625882288383276326864419505308687247 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G027082F00AtanSeries.hi) = N3.frac (75425588678552552174660474698310869998267240479438440359032000535939932887264178136150332994257346428103607793384913472178500652103625882288383276326864419505308687247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082F00AtanShifted.lo = N3.frac (75425588678349897333525452014616684213190763188628175165041132199972307996116946555576724728425470159920398032865805912792877979118567283569353714092682158485103715441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c737f2d0f1443a4e
  have hBridge21 : q11EdgeS004G027082F00AtanShifted.hi = N3.frac (75425588678552552174660474698310869998267240479438440359032000535939932887264178136150332994257346428103607793384913472178500652103625882288383276326864419505308687247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d88d0a99631e7a7
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (75425588678349897333525452014616684213190763188628175165041132199972307996116946555576724728425470159920398032865805912792877979118567283569353714092682158485103715441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (75425588678349897333525452014616684213190763188628175165041132199972307996116946555576724728425470159920398032865805912792877979118567283569353714092682158485103715441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G027082F00AtanSeries.lo) = q11EdgeS004G027082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (75425588678552552174660474698310869998267240479438440359032000535939932887264178136150332994257346428103607793384913472178500652103625882288383276326864419505308687247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (75425588678552552174660474698310869998267240479438440359032000535939932887264178136150332994257346428103607793384913472178500652103625882288383276326864419505308687247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G027082F00AtanSeries.hi) = q11EdgeS004G027082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_94ba8528a127315d : q11EdgeS004G027082F00AtanPositive.lo = N3.frac (269705763544314712125521519559040863104075734867781362942775974140439884154262581318585869181656216219696194420490336962849414817598440530385563521202221218771699246193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df88e63a5383ad9f : q11EdgeS004G027082F00AtanPositive.hi = N3.frac (269705763544517366967755129457180235374016150027466887326160948752472693619553959190146390494168845162553772840482061677242025022711341014482135693315103017382699850639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G027082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F00AtanPositive_exact : atanP q11EdgeS004G027082F00AtanMagnitude = q11EdgeS004G027082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082F00AtanMagnitude q11EdgeS004G027082F00AtanReduced q11EdgeS004G027082F00AtanShifted q11EdgeS004G027082F00AtanPositive
    q11EdgeS004G027082F00AtanReduced_exact q11EdgeS004G027082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F00AtanMagnitude = N3.frac (14910955273652021035101) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (1 : Int) * 5329722035150000000000 < (14910955273652021035101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9581233238502021035100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082F00AtanShifted.lo = N3.frac (75425588678349897333525452014616684213190763188628175165041132199972307996116946555576724728425470159920398032865805912792877979118567283569353714092682158485103715441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c737f2d0f1443a4e
  have hBridge24 : q11EdgeS004G027082F00AtanShifted.hi = N3.frac (75425588678552552174660474698310869998267240479438440359032000535939932887264178136150332994257346428103607793384913472178500652103625882288383276326864419505308687247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d88d0a99631e7a7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (75425588678552552174660474698310869998267240479438440359032000535939932887264178136150332994257346428103607793384913472178500652103625882288383276326864419505308687247 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (269705763544314712125521519559040863104075734867781362942775974140439884154262581318585869181656216219696194420490336962849414817598440530385563521202221218771699246193 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082F00AtanShifted.hi) = N3.frac (269705763544314712125521519559040863104075734867781362942775974140439884154262581318585869181656216219696194420490336962849414817598440530385563521202221218771699246193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (75425588678349897333525452014616684213190763188628175165041132199972307996116946555576724728425470159920398032865805912792877979118567283569353714092682158485103715441 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (269705763544517366967755129457180235374016150027466887326160948752472693619553959190146390494168845162553772840482061677242025022711341014482135693315103017382699850639 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082F00AtanShifted.lo) = N3.frac (269705763544517366967755129457180235374016150027466887326160948752472693619553959190146390494168845162553772840482061677242025022711341014482135693315103017382699850639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082F00AtanPositive.lo = N3.frac (269705763544314712125521519559040863104075734867781362942775974140439884154262581318585869181656216219696194420490336962849414817598440530385563521202221218771699246193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_94ba8528a127315d
  have hBridge46 : q11EdgeS004G027082F00AtanPositive.hi = N3.frac (269705763544517366967755129457180235374016150027466887326160948752472693619553959190146390494168845162553772840482061677242025022711341014482135693315103017382699850639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df88e63a5383ad9f
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (269705763544314712125521519559040863104075734867781362942775974140439884154262581318585869181656216219696194420490336962849414817598440530385563521202221218771699246193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (269705763544314712125521519559040863104075734867781362942775974140439884154262581318585869181656216219696194420490336962849414817598440530385563521202221218771699246193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082F00AtanShifted.hi) = q11EdgeS004G027082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (269705763544517366967755129457180235374016150027466887326160948752472693619553959190146390494168845162553772840482061677242025022711341014482135693315103017382699850639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (269705763544517366967755129457180235374016150027466887326160948752472693619553959190146390494168845162553772840482061677242025022711341014482135693315103017382699850639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082F00AtanShifted.lo) = q11EdgeS004G027082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082F00AtanValue_exact : atanI q11EdgeS004G027082F00AtanArgument = q11EdgeS004G027082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082F00AtanArgument q11EdgeS004G027082F00AtanMagnitude q11EdgeS004G027082F00AtanPositive q11EdgeS004G027082F00AtanValue
    q11EdgeS004G027082F00AtanMagnitude_exact q11EdgeS004G027082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F00AtanArgument = N3.frac (14910955273652021035101) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (0 : Int) * 5329722035150000000000 ≤ (14910955273652021035101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14910955273652021035101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082F00AtanPositive.lo = N3.frac (269705763544314712125521519559040863104075734867781362942775974140439884154262581318585869181656216219696194420490336962849414817598440530385563521202221218771699246193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_94ba8528a127315d
  have hBridge10 : q11EdgeS004G027082F00AtanPositive.hi = N3.frac (269705763544517366967755129457180235374016150027466887326160948752472693619553959190146390494168845162553772840482061677242025022711341014482135693315103017382699850639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df88e63a5383ad9f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1349663546034 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (269705763544314712125521519559040863104075734867781362942775974140439884154262581318585869181656216219696194420490336962849414817598440530385563521202221218771699246193 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37472422782200380230193775163515245579375932866522115849964241053474187098239227553120585500889827527983314436033781703376176837500778427541950766517645503177601056768 rfl
  have hInt13 : (269705763544314712125521519559040863104075734867781362942775974140439884154262581318585869181656216219696194420490336962849414817598440530385563521202221218771699246193 : Int) * 1099511627776 < ((1349663546034 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 182245020106836916742593798611536592299445322346514798978865017143908422237911307381753146393633603473414191989534595372132345138239129090617175761482354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G027082F00AtanPositive.lo) = N3.frac (1349663546034) 1099511627776 := root129_rdn_cert (1349663546034 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1349663546036 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (269705763544517366967755129457180235374016150027466887326160948752472693619553959190146390494168845162553772840482061677242025022711341014482135693315103017382699850639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40576335354127974017212959625485354455612564693237325557763394357074635459503738238147499124792534029257229181972946397022103987481340651081523847581535917718963748863 rfl
  have hInt17 : (269705763544517366967755129457180235374016150027466887326160948752472693619553959190146390494168845162553772840482061677242025022711341014482135693315103017382699850639 : Int) * 1099511627776 ≤ (1349663546036 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179141107534909322955574614149566483423208690519799589271065863840307973876646796696726232769730896972140277243595430678486417988258566867077602680418464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G027082F00AtanPositive.hi) = N3.frac (1349663546036) 1099511627776 := root129_rup_cert (1349663546036 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082F00AtanValue.lo = N3.frac (674831773017) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G027082F00AtanValue.hi = N3.frac (337415886509) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1349663546034 : Int) * 549755813888 = (674831773017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082F00AtanPositive.lo) = q11EdgeS004G027082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1349663546036 : Int) * 274877906944 = (337415886509 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082F00AtanPositive.hi) = q11EdgeS004G027082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082F00 : EV := ⟨⟨((532827452855 : Rat) / 549755813888), ((1065654905715 : Rat) / 1099511627776)⟩, ⟨((525928317509 : Rat) / 549755813888), ((1051856635019 : Rat) / 1099511627776)⟩, ⟨((674831773017 : Rat) / 549755813888), ((337415886509 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G027082F00AtU_exact : edge q11EdgeS004G027082F00U q11EdgeS004G027082Y = q11EdgeS004G027082F00 := by
  refine q11Edge082_exact q11EdgeS004G027082F00U q11EdgeS004G027082Y q11EdgeS004G027082F00LogArgument q11EdgeS004G027082F00AtanArgument q11EdgeS004G027082F00LogValue q11EdgeS004G027082F00AtanValue q11EdgeS004G027082F00
    q11EdgeS004G027082F00LogArgument_exact q11EdgeS004G027082F00AtanArgument_exact q11EdgeS004G027082F00LogValue_exact q11EdgeS004G027082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F00U = N3.frac (14910955273652021035101) (6083348409525503245000) := rfl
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
  have hInt18 : (0 : Int) * 6083348409525503245000 ≤ (14910955273652021035101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14910955273652021035101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082F00LogValue.lo = N3.frac (525928317509) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G027082F00LogValue.hi = N3.frac (1051856635019) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (525928317509 : Int) * (549755813888 : Int) = (525928317509 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.lo) = N3.frac (525928317509) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1051856635019 : Int) * (1099511627776 : Int) = (1051856635019 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.hi) = N3.frac (1051856635019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082F00AtanValue.lo = N3.frac (674831773017) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G027082F00AtanValue.hi = N3.frac (337415886509) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((525928317509 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-23827496379 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.lo) - (1 : Rat)) = N3.frac (-23827496379) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3344356156042963368347760066560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14910955273652021035101 : Int) * (-23827496379 : Int) * (3344356156042963368347760066560000 : Int) = (-355290732790374485319900909399279 : Int) * 6083348409525503245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.lo) - (1 : Rat))) = N3.frac (-355290732790374485319900909399279) (3344356156042963368347760066560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (674831773017 : Int) * (5225556493817130263043375104 : Int) = (5619790266668825149293046875 : Int) * 1216669681905100649 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082F00AtanValue.lo) = N3.frac (5619790266668825149293046875) (5225556493817130263043375104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3344356156042963368347760066560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3344356156042963368347760066560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-355290732790374485319900909399279 : Int) * 5225556493817130263043375104 + (5619790266668825149293046875 : Int) * 3344356156042963368347760066560000) * (3344356156042963368347760066560000 : Int) = (3241375037877673610227649090600721 : Int) * 3344356156042963368347760066560000 * 5225556493817130263043375104 := rfl
  have hBridge57 : ((q11EdgeS004G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F00AtanValue.lo)) = N3.frac (3241375037877673610227649090600721) (3344356156042963368347760066560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1051856635019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-47654992757 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.hi) - (1 : Rat)) = N3.frac (-47654992757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14910955273652021035101 : Int) * (-47654992757 : Int) * (6688712312085926736695520133120000 : Int) = (-710581465565838015366149797763457 : Int) * 6083348409525503245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.hi) - (1 : Rat))) = N3.frac (-710581465565838015366149797763457) (6688712312085926736695520133120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2612778246908565131521687552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (337415886509 : Int) * (2612778246908565131521687552 : Int) = (2809895133338576419986484375 : Int) * 1216669681905100649 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082F00AtanValue.hi) = N3.frac (2809895133338576419986484375) (2612778246908565131521687552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2612778246908565131521687552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-710581465565838015366149797763457 : Int) * 2612778246908565131521687552 + (2809895133338576419986484375 : Int) * 6688712312085926736695520133120000) * (6688712312085926736695520133120000 : Int) = (6482750075780917619799250202236543 : Int) * 6688712312085926736695520133120000 * 2612778246908565131521687552 := rfl
  have hBridge77 : ((q11EdgeS004G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F00AtanValue.hi)) = N3.frac (6482750075780917619799250202236543) (6688712312085926736695520133120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3344356156042963368347760066560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1065654905710 : Int) * 3344356156042963368347760066560000 ≤ (3241375037877673610227649090600721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 752392543824761308424724331626496 rfl
  have hInt80 : (3241375037877673610227649090600721 : Int) * 1099511627776 < ((1065654905710 : Int)+1) * 3344356156042963368347760066560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2591963612218202059923035734933503 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F00AtanValue.lo))) = N3.frac (1065654905710) 1099511627776 := root129_rdn_cert (1065654905710 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6688712312085926736695520133120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1065654905715 : Int)-1) * 6688712312085926736695520133120000 < (6482750075780917619799250202236543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2864887244856864819216261073338367 rfl
  have hInt84 : (6482750075780917619799250202236543 : Int) * 1099511627776 ≤ (1065654905715 : Int) * 6688712312085926736695520133120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3823825067229061917479259059781632 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F00AtanValue.hi))) = N3.frac (1065654905715) 1099511627776 := root129_rup_cert (1065654905715 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082F00.g.lo = N3.frac (532827452855) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1065654905710 : Int) * 549755813888 = (532827452855 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F00AtanValue.lo))) = q11EdgeS004G027082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082F00.g.hi = N3.frac (1065654905715) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1065654905715 : Int) * 1099511627776 = (1065654905715 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F00AtanValue.hi))) = q11EdgeS004G027082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082F00.l.lo = N3.frac (525928317509) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (525928317509 : Int) * 549755813888 = (525928317509 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.lo) = q11EdgeS004G027082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082F00.l.hi = N3.frac (1051856635019) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1051856635019 : Int) * 1099511627776 = (1051856635019 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F00LogValue.hi) = q11EdgeS004G027082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082F00.a.lo = N3.frac (674831773017) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (674831773017 : Int) * 549755813888 = (674831773017 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G027082F00AtanValue.lo = q11EdgeS004G027082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082F00.a.hi = N3.frac (337415886509) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (337415886509 : Int) * 274877906944 = (337415886509 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G027082F00AtanValue.hi = q11EdgeS004G027082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082F00_exact : edge (q11EdgeS004G027082X + frequencyEdge 0) q11EdgeS004G027082Y = q11EdgeS004G027082F00 := by
  rw [q11EdgeS004G027082F00U_exact]
  exact q11EdgeS004G027082F00AtU_exact

end Li2Lean.P0.Q11Data
end
