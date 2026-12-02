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
def q11EdgeS004G027082F04U : Rat := ((39244348911754034015101 : Rat) / 6083348409525503245000)
def q11EdgeS004G027082F04LogArgument : Rat := ((1568524858479453491715862841105951335096040201 : Rat) / 37007127871676469940066328070505530025000000)
def q11EdgeS004G027082F04AtanArgument : Rat := ((39244348911754034015101 : Rat) / 5329722035150000000000)
theorem q11EdgeS004G027082F04U_exact : q11EdgeS004G027082X + frequencyEdge 4 = q11EdgeS004G027082F04U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 2 + (9 : Int) * 6083348409525503245000) * (6083348409525503245000 : Int) = (39244348911754034015101 : Int) * 6083348409525503245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G027082X + frequencyEdge 4) = N3.frac (39244348911754034015101) (6083348409525503245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082F04U = N3.frac (39244348911754034015101) (6083348409525503245000) := rfl
  have hInt9 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (39244348911754034015101 : Int) * 6083348409525503245000 = (39244348911754034015101 : Int) * 6083348409525503245000 := rfl
  have hBridge12 : (q11EdgeS004G027082X + frequencyEdge 4) = q11EdgeS004G027082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082F04LogArgument_exact : q11EdgeS004G027082F04U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082F04LogArgument := by
  have hBridge1 : q11EdgeS004G027082F04U = N3.frac (39244348911754034015101) (6083348409525503245000) := rfl
  have hInt2 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39244348911754034015101 : Int) * (39244348911754034015101 : Int) * (37007127871676469940066328070505530025000000 : Int) = (1540118921507490033880340341105951335096040201 : Int) * 6083348409525503245000 * 6083348409525503245000 := rfl
  have hBridge6 : (q11EdgeS004G027082F04U * q11EdgeS004G027082F04U) = N3.frac (1540118921507490033880340341105951335096040201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04U ^ 2) = (q11EdgeS004G027082F04U * q11EdgeS004G027082F04U) := pow_two q11EdgeS004G027082F04U
  have hBridge8 : (q11EdgeS004G027082F04U ^ 2) = N3.frac (1540118921507490033880340341105951335096040201) (37007127871676469940066328070505530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1540118921507490033880340341105951335096040201 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 37007127871676469940066328070505530025000000) * (37007127871676469940066328070505530025000000 : Int) = (1568524858479453491715862841105951335096040201 : Int) * 37007127871676469940066328070505530025000000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082F04U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (1568524858479453491715862841105951335096040201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082F04LogArgument = N3.frac (1568524858479453491715862841105951335096040201) (37007127871676469940066328070505530025000000) := rfl
  have hInt23 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1568524858479453491715862841105951335096040201 : Int) * 37007127871676469940066328070505530025000000 = (1568524858479453491715862841105951335096040201 : Int) * 37007127871676469940066328070505530025000000 := rfl
  have hBridge26 : ((q11EdgeS004G027082F04U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082F04AtanArgument_exact : q11EdgeS004G027082F04U / q11EdgeS004G027082Y = q11EdgeS004G027082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G027082F04U = N3.frac (39244348911754034015101) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39244348911754034015101 : Int) * 1216669681905100649 * (5329722035150000000000 : Int) = (39244348911754034015101 : Int) * 6083348409525503245000 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082F04U / q11EdgeS004G027082Y) = N3.frac (39244348911754034015101) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082F04AtanArgument = N3.frac (39244348911754034015101) (5329722035150000000000) := rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39244348911754034015101 : Int) * 5329722035150000000000 = (39244348911754034015101 : Int) * 5329722035150000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082F04U / q11EdgeS004G027082Y) = q11EdgeS004G027082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082F04LogK : Int := 5
def q11EdgeS004G027082F04LogDown : Rat := ((1456316846525 : Rat) / 1099511627776)
def q11EdgeS004G027082F04LogUp : Rat := ((728158423263 : Rat) / 549755813888)
def q11EdgeS004G027082F04LogY : Rat := ((356805218749 : Rat) / 2555828474301)
theorem q11EdgeS004G027082F04LogK_exact : logRed q11EdgeS004G027082F04LogArgument = q11EdgeS004G027082F04LogK := by
  have hBridge1 : q11EdgeS004G027082F04LogArgument = N3.frac (1568524858479453491715862841105951335096040201) (37007127871676469940066328070505530025000000) := rfl
  have hInt2 : (37007127871676469940066328070505530025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15404108731003036550108345414767954136999801 : Int) * 1568524858479453491715862841105951335096040201 + (-652893884418166679220802800536898497905046697 : Int) * 37007127871676469940066328070505530025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082F04LogArgument.num = (1568524858479453491715862841105951335096040201 : Int) ∧ q11EdgeS004G027082F04LogArgument.den = (37007127871676469940066328070505530025000000 : Nat) := N3.canonical hInt2 (15404108731003036550108345414767954136999801) (-652893884418166679220802800536898497905046697) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1568524858479453491715862841105951335096040201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1568524858479453491715862841105951335096040201 : Nat) < 2 ^ (150 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1568524858479453491715862841105951335096040201 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37007127871676469940066328070505530025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37007127871676469940066328070505530025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37007127871676469940066328070505530025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2368456183787294076164244996512353921600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1568524858479453491715862841105951335096040201 : Int) * 1 * (2368456183787294076164244996512353921600000000 : Int) = (1568524858479453491715862841105951335096040201 : Int) * 37007127871676469940066328070505530025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082F04LogArgument / pow2z (6 : Int)) = N3.frac (1568524858479453491715862841105951335096040201) (2368456183787294076164244996512353921600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2368456183787294076164244996512353921600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2368456183787294076164244996512353921599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1568524858479453491715862841105951335096040201 : Int) * 3 ≤ (4 : Int) * 2368456183787294076164244996512353921600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4768250159710815829509391462731561681111879397 rfl
  have hBridge42 : (q11EdgeS004G027082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2368456183787294076164244996512353921600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2368456183787294076164244996512353921599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1568524858479453491715862841105951335096040201 : Int) * 3 < (2 : Int) * 2368456183787294076164244996512353921600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31337792136227677180901469706853837911879396 rfl
  have hBridge46 : (q11EdgeS004G027082F04LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 144 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G027082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1568524858479453491715862841105951335096040201 : Int) - (Nat.log2 37007127871676469940066328070505530025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G027082F04LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS004G027082F04LogDown_exact : rdn (q11EdgeS004G027082F04LogArgument / pow2z q11EdgeS004G027082F04LogK) = q11EdgeS004G027082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G027082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G027082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F04LogArgument = N3.frac (1568524858479453491715862841105951335096040201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1184228091893647038082122498256176960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1568524858479453491715862841105951335096040201 : Int) * 1 * (1184228091893647038082122498256176960800000000 : Int) = (1568524858479453491715862841105951335096040201 : Int) * 37007127871676469940066328070505530025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F04LogArgument / pow2z q11EdgeS004G027082F04LogK) = N3.frac (1568524858479453491715862841105951335096040201) (1184228091893647038082122498256176960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1184228091893647038082122498256176960800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1456316846525 : Int) * 1184228091893647038082122498256176960800000000 ≤ (1568524858479453491715862841105951335096040201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 989974746232063065566153377873057473444222976 rfl
  have hInt18 : (1568524858479453491715862841105951335096040201 : Int) * 1099511627776 < ((1456316846525 : Int)+1) * 1184228091893647038082122498256176960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194253345661583972515969120383119487355777023 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082F04LogArgument / pow2z q11EdgeS004G027082F04LogK)) = N3.frac (1456316846525) 1099511627776 := root129_rdn_cert (1456316846525 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082F04LogDown = N3.frac (1456316846525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1456316846525 : Int) * 1099511627776 = (1456316846525 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082F04LogArgument / pow2z q11EdgeS004G027082F04LogK)) = q11EdgeS004G027082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082F04LogUp_exact : rup (q11EdgeS004G027082F04LogArgument / pow2z q11EdgeS004G027082F04LogK) = q11EdgeS004G027082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G027082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G027082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F04LogArgument = N3.frac (1568524858479453491715862841105951335096040201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1184228091893647038082122498256176960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1568524858479453491715862841105951335096040201 : Int) * 1 * (1184228091893647038082122498256176960800000000 : Int) = (1568524858479453491715862841105951335096040201 : Int) * 37007127871676469940066328070505530025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F04LogArgument / pow2z q11EdgeS004G027082F04LogK) = N3.frac (1568524858479453491715862841105951335096040201) (1184228091893647038082122498256176960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1184228091893647038082122498256176960800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1456316846526 : Int)-1) * 1184228091893647038082122498256176960800000000 < (1568524858479453491715862841105951335096040201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 989974746232063065566153377873057473444222975 rfl
  have hInt18 : (1568524858479453491715862841105951335096040201 : Int) * 1099511627776 ≤ (1456316846526 : Int) * 1184228091893647038082122498256176960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194253345661583972515969120383119487355777024 rfl
  have hBridge19 : (rup (q11EdgeS004G027082F04LogArgument / pow2z q11EdgeS004G027082F04LogK)) = N3.frac (1456316846526) 1099511627776 := root129_rup_cert (1456316846526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082F04LogUp = N3.frac (728158423263) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1456316846526 : Int) * 549755813888 = (728158423263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082F04LogArgument / pow2z q11EdgeS004G027082F04LogK)) = q11EdgeS004G027082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082F04LogY_exact : logCoordinate q11EdgeS004G027082F04LogDown = q11EdgeS004G027082F04LogY := by
  have hBridge1 : q11EdgeS004G027082F04LogDown = N3.frac (1456316846525) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1456316846525 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (356805218749 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082F04LogDown - (1 : Rat)) = N3.frac (356805218749) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1456316846525 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2555828474301 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082F04LogDown + (1 : Rat)) = N3.frac (2555828474301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (356805218749 : Int) * 1099511627776 * (2555828474301 : Int) = (356805218749 : Int) * 1099511627776 * (2555828474301 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082F04LogDown - (1 : Rat)) / (q11EdgeS004G027082F04LogDown + (1 : Rat))) = N3.frac (356805218749) (2555828474301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082F04LogDown = ((q11EdgeS004G027082F04LogDown - (1 : Rat)) / (q11EdgeS004G027082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082F04LogDown = N3.frac (356805218749) (2555828474301) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt23 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356805218749 : Int) * 2555828474301 = (356805218749 : Int) * 2555828474301 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082F04LogDown = q11EdgeS004G027082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082F04LogH0 : Rat := ((658453683613139307093987163707047198224277858106144335214710082984047506276818855656013530202195833020646718783827863285531316 : Rat) / 654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055)
def q11EdgeS004G027082F04LogH1 : Rat := ((33776531168566858628915884898619288537822928005269358560752324488279841143242023674468014542403291261 : Rat) / 100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055)
def q11EdgeS004G027082F04LogH2 : Rat := ((3109416183202562847411430398748285672700658970054895676110392841160600860576 : Rat) / 15330379827863856798315638323199686768461593130354364633909445820106000769055)
def q11EdgeS004G027082F04LogH3 : Rat := ((476602951685756878974744953642476282666641841114471 : Rat) / 3285621579699200668717391983505468139790349572464477)
def q11EdgeS004G027082F04LogH4 : Rat := ((8111182307518249695772180 : Rat) / 71854851090525551591824611)
def q11EdgeS004G027082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082F04LogP1 : Rat := ((127309964126521741125001 : Rat) / 6532259190047777417438601)
def q11EdgeS004G027082F04LogP2 : Rat := ((16207826965896252631690144597229769309107250001 : Rat) / 42670410125963645048277817967603482334939604837201)
def q11EdgeS004G027082F04LogP3 : Rat := ((2063417869597123637853313654729382772667902824581244783256487098375001 : Rat) / 278734178688433759969375242239994304881119875097352084252899014911018195801)
def q11EdgeS004G027082F04LogP4 : Rat := ((262693654956433726368522747035270948601307344961114444582668382160844412192251541180714500001 : Rat) / 1820763900317940774475808447014539467341661334199964438841332038757189252978000356264359517713514401)
def q11EdgeS004G027082F04LogP5 : Rat := ((33443519788768457879940725432713728979475069165849885346379303013166833149718212285834284557966139027201514955625001 : Rat) / 11893701720759103942867942717097136297371272238058543463246852227234217596826187161249526907440867034303217002900747346793001)
def q11EdgeS004G027082F04LogP6 : Rat := ((4257693304572732330054181030943784820683117759301846785973784956426060036059805125761649665399694646476882622545987849372393440614821750001 : Rat) / 77692742369115720858967268504202748324758751373096652650510261376263570433649056521241691716991510469615960972032593339258202306217833508509174031601)
theorem q11EdgeS004G027082F04LogH6_exact : hsum (q11EdgeS004G027082F04LogY ^ 2) 6 0 = q11EdgeS004G027082F04LogH6 := by
  have hBridge1 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt2 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge6 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge8 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082F04LogH5_exact : hsum (q11EdgeS004G027082F04LogY ^ 2) 5 1 = q11EdgeS004G027082F04LogH5 := by
  have hBridge1 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt2 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge6 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge8 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127309964126521741125001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6532259190047777417438601 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH6)) = q11EdgeS004G027082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F04LogY ^ 2) 5 0 q11EdgeS004G027082F04LogH6 q11EdgeS004G027082F04LogH5 q11EdgeS004G027082F04LogH6_exact hBridge32
theorem q11EdgeS004G027082F04LogH4_exact : hsum (q11EdgeS004G027082F04LogY ^ 2) 4 2 = q11EdgeS004G027082F04LogH4 := by
  have hBridge1 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt2 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge6 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge8 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F04LogH4 = N3.frac (8111182307518249695772180) (71854851090525551591824611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71854851090525551591824611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127309964126521741125001 : Int) * (1 : Int) * (71854851090525551591824611 : Int) = (127309964126521741125001 : Int) * 6532259190047777417438601 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH5) = N3.frac (127309964126521741125001) (71854851090525551591824611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71854851090525551591824611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71854851090525551591824611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71854851090525551591824611 + (127309964126521741125001 : Int) * 9) * (71854851090525551591824611 : Int) = (8111182307518249695772180 : Int) * 9 * 71854851090525551591824611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH5)) = N3.frac (8111182307518249695772180) (71854851090525551591824611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71854851090525551591824611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71854851090525551591824611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8111182307518249695772180 : Int) * 71854851090525551591824611 = (8111182307518249695772180 : Int) * 71854851090525551591824611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH5)) = q11EdgeS004G027082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F04LogY ^ 2) 4 1 q11EdgeS004G027082F04LogH5 q11EdgeS004G027082F04LogH4 q11EdgeS004G027082F04LogH5_exact hBridge32
theorem q11EdgeS004G027082F04LogH3_exact : hsum (q11EdgeS004G027082F04LogY ^ 2) 3 3 = q11EdgeS004G027082F04LogH3 := by
  have hBridge1 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt2 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge6 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge8 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F04LogH3 = N3.frac (476602951685756878974744953642476282666641841114471) (3285621579699200668717391983505468139790349572464477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F04LogH4 = N3.frac (8111182307518249695772180) (71854851090525551591824611) := rfl
  have hInt19 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71854851090525551591824611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (469374511385600095531055997643638305684335653209211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127309964126521741125001 : Int) * (8111182307518249695772180 : Int) * (469374511385600095531055997643638305684335653209211 : Int) = (1032634328593826206241279428405425283186598272180 : Int) * 6532259190047777417438601 * 71854851090525551591824611 := rfl
  have hBridge23 : ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH4) = N3.frac (1032634328593826206241279428405425283186598272180) (469374511385600095531055997643638305684335653209211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (469374511385600095531055997643638305684335653209211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3285621579699200668717391983505468139790349572464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 469374511385600095531055997643638305684335653209211 + (1032634328593826206241279428405425283186598272180 : Int) * 7) * (3285621579699200668717391983505468139790349572464477 : Int) = (476602951685756878974744953642476282666641841114471 : Int) * 7 * 469374511385600095531055997643638305684335653209211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH4)) = N3.frac (476602951685756878974744953642476282666641841114471) (3285621579699200668717391983505468139790349572464477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3285621579699200668717391983505468139790349572464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3285621579699200668717391983505468139790349572464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (476602951685756878974744953642476282666641841114471 : Int) * 3285621579699200668717391983505468139790349572464477 = (476602951685756878974744953642476282666641841114471 : Int) * 3285621579699200668717391983505468139790349572464477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH4)) = q11EdgeS004G027082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F04LogY ^ 2) 3 2 q11EdgeS004G027082F04LogH4 q11EdgeS004G027082F04LogH3 q11EdgeS004G027082F04LogH4_exact hBridge32
theorem q11EdgeS004G027082F04LogH2_exact : hsum (q11EdgeS004G027082F04LogY ^ 2) 2 4 = q11EdgeS004G027082F04LogH2 := by
  have hBridge1 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt2 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge6 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge8 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F04LogH2 = N3.frac (3109416183202562847411430398748285672700658970054895676110392841160600860576) (15330379827863856798315638323199686768461593130354364633909445820106000769055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F04LogH3 = N3.frac (476602951685756878974744953642476282666641841114471) (3285621579699200668717391983505468139790349572464477) := rfl
  have hInt19 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3285621579699200668717391983505468139790349572464477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3066075965572771359663127664639937353692318626070872926781889164021200153811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127309964126521741125001 : Int) * (476602951685756878974744953642476282666641841114471 : Int) * (3066075965572771359663127664639937353692318626070872926781889164021200153811 : Int) = (8668043525958297549660546821669663801668068796804549865700735427880141353 : Int) * 6532259190047777417438601 * 3285621579699200668717391983505468139790349572464477 := rfl
  have hBridge23 : ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH3) = N3.frac (8668043525958297549660546821669663801668068796804549865700735427880141353) (3066075965572771359663127664639937353692318626070872926781889164021200153811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3066075965572771359663127664639937353692318626070872926781889164021200153811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15330379827863856798315638323199686768461593130354364633909445820106000769055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3066075965572771359663127664639937353692318626070872926781889164021200153811 + (8668043525958297549660546821669663801668068796804549865700735427880141353 : Int) * 5) * (15330379827863856798315638323199686768461593130354364633909445820106000769055 : Int) = (3109416183202562847411430398748285672700658970054895676110392841160600860576 : Int) * 5 * 3066075965572771359663127664639937353692318626070872926781889164021200153811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH3)) = N3.frac (3109416183202562847411430398748285672700658970054895676110392841160600860576) (15330379827863856798315638323199686768461593130354364633909445820106000769055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15330379827863856798315638323199686768461593130354364633909445820106000769055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15330379827863856798315638323199686768461593130354364633909445820106000769055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3109416183202562847411430398748285672700658970054895676110392841160600860576 : Int) * 15330379827863856798315638323199686768461593130354364633909445820106000769055 = (3109416183202562847411430398748285672700658970054895676110392841160600860576 : Int) * 15330379827863856798315638323199686768461593130354364633909445820106000769055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH3)) = q11EdgeS004G027082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F04LogY ^ 2) 2 3 q11EdgeS004G027082F04LogH3 q11EdgeS004G027082F04LogH2 q11EdgeS004G027082F04LogH3_exact hBridge32
theorem q11EdgeS004G027082F04LogH1_exact : hsum (q11EdgeS004G027082F04LogY ^ 2) 1 5 = q11EdgeS004G027082F04LogH1 := by
  have hBridge1 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt2 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge6 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge8 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F04LogH1 = N3.frac (33776531168566858628915884898619288537822928005269358560752324488279841143242023674468014542403291261) (100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F04LogH2 = N3.frac (3109416183202562847411430398748285672700658970054895676110392841160600860576) (15330379827863856798315638323199686768461593130354364633909445820106000769055) := rfl
  have hInt19 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15330379827863856798315638323199686768461593130354364633909445820106000769055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127309964126521741125001 : Int) * (3109416183202562847411430398748285672700658970054895676110392841160600860576 : Int) * (100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 : Int) = (395859662737944430192730036686064969892470211603343848661237111064704838645350476288090050988860576 : Int) * 6532259190047777417438601 * 15330379827863856798315638323199686768461593130354364633909445820106000769055 := rfl
  have hBridge23 : ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH2) = N3.frac (395859662737944430192730036686064969892470211603343848661237111064704838645350476288090050988860576) (100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 + (395859662737944430192730036686064969892470211603343848661237111064704838645350476288090050988860576 : Int) * 3) * (100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 : Int) = (33776531168566858628915884898619288537822928005269358560752324488279841143242023674468014542403291261 : Int) * 3 * 100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH2)) = N3.frac (33776531168566858628915884898619288537822928005269358560752324488279841143242023674468014542403291261) (100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33776531168566858628915884898619288537822928005269358560752324488279841143242023674468014542403291261 : Int) * 100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 = (33776531168566858628915884898619288537822928005269358560752324488279841143242023674468014542403291261 : Int) * 100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH2)) = q11EdgeS004G027082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F04LogY ^ 2) 1 4 q11EdgeS004G027082F04LogH2 q11EdgeS004G027082F04LogH1 q11EdgeS004G027082F04LogH2_exact hBridge32
theorem q11EdgeS004G027082F04LogH0_exact : hsum (q11EdgeS004G027082F04LogY ^ 2) 0 6 = q11EdgeS004G027082F04LogH0 := by
  have hBridge1 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt2 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge6 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge8 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F04LogH0 = N3.frac (658453683613139307093987163707047198224277858106144335214710082984047506276818855656013530202195833020646718783827863285531316) (654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F04LogH1 = N3.frac (33776531168566858628915884898619288537822928005269358560752324488279841143242023674468014542403291261) (100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055) := rfl
  have hInt19 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127309964126521741125001 : Int) * (33776531168566858628915884898619288537822928005269358560752324488279841143242023674468014542403291261 : Int) * (654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 : Int) = (4300088971388590236250314266704701868857885012924444736133210486165538451378561787289550292948146133969783624286759211916261 : Int) * 6532259190047777417438601 * 100142014517486742596169464585799670703791373380998044136273262131645408913790019594539773474243292055 := rfl
  have hBridge23 : ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH1) = N3.frac (4300088971388590236250314266704701868857885012924444736133210486165538451378561787289550292948146133969783624286759211916261) (654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 + (4300088971388590236250314266704701868857885012924444736133210486165538451378561787289550292948146133969783624286759211916261 : Int) * 1) * (654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 : Int) = (658453683613139307093987163707047198224277858106144335214710082984047506276818855656013530202195833020646718783827863285531316 : Int) * 1 * 654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH1)) = N3.frac (658453683613139307093987163707047198224277858106144335214710082984047506276818855656013530202195833020646718783827863285531316) (654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (658453683613139307093987163707047198224277858106144335214710082984047506276818855656013530202195833020646718783827863285531316 : Int) * 654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 = (658453683613139307093987163707047198224277858106144335214710082984047506276818855656013530202195833020646718783827863285531316 : Int) * 654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082F04LogY ^ 2) * q11EdgeS004G027082F04LogH1)) = q11EdgeS004G027082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F04LogY ^ 2) 0 5 q11EdgeS004G027082F04LogH1 q11EdgeS004G027082F04LogH0 q11EdgeS004G027082F04LogH1_exact hBridge32
theorem q11EdgeS004G027082F04LogP0_exact : (q11EdgeS004G027082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082F04LogP0 := by
  have hBridge1 : q11EdgeS004G027082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082F04LogP1_exact : (q11EdgeS004G027082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082F04LogP1 := by
  have hBridge1 : q11EdgeS004G027082F04LogP1 = N3.frac (127309964126521741125001) (6532259190047777417438601) := rfl
  have hBridge2 : q11EdgeS004G027082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt4 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge8 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge10 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (127309964126521741125001 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 1 * 6532259190047777417438601 := rfl
  have hBridge15 : (q11EdgeS004G027082F04LogP0 * (q11EdgeS004G027082F04LogY ^ 2)) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127309964126521741125001 : Int) * 6532259190047777417438601 = (127309964126521741125001 : Int) * 6532259190047777417438601 := rfl
  have hBridge19 : (q11EdgeS004G027082F04LogP0 * (q11EdgeS004G027082F04LogY ^ 2)) = q11EdgeS004G027082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F04LogY ^ 2) 0 q11EdgeS004G027082F04LogP0 q11EdgeS004G027082F04LogP1 q11EdgeS004G027082F04LogP0_exact hBridge19
theorem q11EdgeS004G027082F04LogP2_exact : (q11EdgeS004G027082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082F04LogP2 := by
  have hBridge1 : q11EdgeS004G027082F04LogP2 = N3.frac (16207826965896252631690144597229769309107250001) (42670410125963645048277817967603482334939604837201) := rfl
  have hBridge2 : q11EdgeS004G027082F04LogP1 = N3.frac (127309964126521741125001) (6532259190047777417438601) := rfl
  have hBridge3 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt4 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge8 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge10 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge9.trans hBridge8
  have hInt11 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42670410125963645048277817967603482334939604837201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127309964126521741125001 : Int) * (127309964126521741125001 : Int) * (42670410125963645048277817967603482334939604837201 : Int) = (16207826965896252631690144597229769309107250001 : Int) * 6532259190047777417438601 * 6532259190047777417438601 := rfl
  have hBridge15 : (q11EdgeS004G027082F04LogP1 * (q11EdgeS004G027082F04LogY ^ 2)) = N3.frac (16207826965896252631690144597229769309107250001) (42670410125963645048277817967603482334939604837201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42670410125963645048277817967603482334939604837201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42670410125963645048277817967603482334939604837201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16207826965896252631690144597229769309107250001 : Int) * 42670410125963645048277817967603482334939604837201 = (16207826965896252631690144597229769309107250001 : Int) * 42670410125963645048277817967603482334939604837201 := rfl
  have hBridge19 : (q11EdgeS004G027082F04LogP1 * (q11EdgeS004G027082F04LogY ^ 2)) = q11EdgeS004G027082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F04LogY ^ 2) 1 q11EdgeS004G027082F04LogP1 q11EdgeS004G027082F04LogP2 q11EdgeS004G027082F04LogP1_exact hBridge19
theorem q11EdgeS004G027082F04LogP3_exact : (q11EdgeS004G027082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082F04LogP3 := by
  have hBridge1 : q11EdgeS004G027082F04LogP3 = N3.frac (2063417869597123637853313654729382772667902824581244783256487098375001) (278734178688433759969375242239994304881119875097352084252899014911018195801) := rfl
  have hBridge2 : q11EdgeS004G027082F04LogP2 = N3.frac (16207826965896252631690144597229769309107250001) (42670410125963645048277817967603482334939604837201) := rfl
  have hBridge3 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt4 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge8 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge10 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge9.trans hBridge8
  have hInt11 : (42670410125963645048277817967603482334939604837201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278734178688433759969375242239994304881119875097352084252899014911018195801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16207826965896252631690144597229769309107250001 : Int) * (127309964126521741125001 : Int) * (278734178688433759969375242239994304881119875097352084252899014911018195801 : Int) = (2063417869597123637853313654729382772667902824581244783256487098375001 : Int) * 42670410125963645048277817967603482334939604837201 * 6532259190047777417438601 := rfl
  have hBridge15 : (q11EdgeS004G027082F04LogP2 * (q11EdgeS004G027082F04LogY ^ 2)) = N3.frac (2063417869597123637853313654729382772667902824581244783256487098375001) (278734178688433759969375242239994304881119875097352084252899014911018195801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (278734178688433759969375242239994304881119875097352084252899014911018195801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278734178688433759969375242239994304881119875097352084252899014911018195801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2063417869597123637853313654729382772667902824581244783256487098375001 : Int) * 278734178688433759969375242239994304881119875097352084252899014911018195801 = (2063417869597123637853313654729382772667902824581244783256487098375001 : Int) * 278734178688433759969375242239994304881119875097352084252899014911018195801 := rfl
  have hBridge19 : (q11EdgeS004G027082F04LogP2 * (q11EdgeS004G027082F04LogY ^ 2)) = q11EdgeS004G027082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F04LogY ^ 2) 2 q11EdgeS004G027082F04LogP2 q11EdgeS004G027082F04LogP3 q11EdgeS004G027082F04LogP2_exact hBridge19
theorem q11EdgeS004G027082F04LogP4_exact : (q11EdgeS004G027082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082F04LogP4 := by
  have hBridge1 : q11EdgeS004G027082F04LogP4 = N3.frac (262693654956433726368522747035270948601307344961114444582668382160844412192251541180714500001) (1820763900317940774475808447014539467341661334199964438841332038757189252978000356264359517713514401) := rfl
  have hBridge2 : q11EdgeS004G027082F04LogP3 = N3.frac (2063417869597123637853313654729382772667902824581244783256487098375001) (278734178688433759969375242239994304881119875097352084252899014911018195801) := rfl
  have hBridge3 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt4 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge8 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge10 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge9.trans hBridge8
  have hInt11 : (278734178688433759969375242239994304881119875097352084252899014911018195801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1820763900317940774475808447014539467341661334199964438841332038757189252978000356264359517713514401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2063417869597123637853313654729382772667902824581244783256487098375001 : Int) * (127309964126521741125001 : Int) * (1820763900317940774475808447014539467341661334199964438841332038757189252978000356264359517713514401 : Int) = (262693654956433726368522747035270948601307344961114444582668382160844412192251541180714500001 : Int) * 278734178688433759969375242239994304881119875097352084252899014911018195801 * 6532259190047777417438601 := rfl
  have hBridge15 : (q11EdgeS004G027082F04LogP3 * (q11EdgeS004G027082F04LogY ^ 2)) = N3.frac (262693654956433726368522747035270948601307344961114444582668382160844412192251541180714500001) (1820763900317940774475808447014539467341661334199964438841332038757189252978000356264359517713514401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1820763900317940774475808447014539467341661334199964438841332038757189252978000356264359517713514401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1820763900317940774475808447014539467341661334199964438841332038757189252978000356264359517713514401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (262693654956433726368522747035270948601307344961114444582668382160844412192251541180714500001 : Int) * 1820763900317940774475808447014539467341661334199964438841332038757189252978000356264359517713514401 = (262693654956433726368522747035270948601307344961114444582668382160844412192251541180714500001 : Int) * 1820763900317940774475808447014539467341661334199964438841332038757189252978000356264359517713514401 := rfl
  have hBridge19 : (q11EdgeS004G027082F04LogP3 * (q11EdgeS004G027082F04LogY ^ 2)) = q11EdgeS004G027082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F04LogY ^ 2) 3 q11EdgeS004G027082F04LogP3 q11EdgeS004G027082F04LogP4 q11EdgeS004G027082F04LogP3_exact hBridge19
theorem q11EdgeS004G027082F04LogP5_exact : (q11EdgeS004G027082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082F04LogP5 := by
  have hBridge1 : q11EdgeS004G027082F04LogP5 = N3.frac (33443519788768457879940725432713728979475069165849885346379303013166833149718212285834284557966139027201514955625001) (11893701720759103942867942717097136297371272238058543463246852227234217596826187161249526907440867034303217002900747346793001) := rfl
  have hBridge2 : q11EdgeS004G027082F04LogP4 = N3.frac (262693654956433726368522747035270948601307344961114444582668382160844412192251541180714500001) (1820763900317940774475808447014539467341661334199964438841332038757189252978000356264359517713514401) := rfl
  have hBridge3 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt4 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge8 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge10 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge9.trans hBridge8
  have hInt11 : (1820763900317940774475808447014539467341661334199964438841332038757189252978000356264359517713514401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11893701720759103942867942717097136297371272238058543463246852227234217596826187161249526907440867034303217002900747346793001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (262693654956433726368522747035270948601307344961114444582668382160844412192251541180714500001 : Int) * (127309964126521741125001 : Int) * (11893701720759103942867942717097136297371272238058543463246852227234217596826187161249526907440867034303217002900747346793001 : Int) = (33443519788768457879940725432713728979475069165849885346379303013166833149718212285834284557966139027201514955625001 : Int) * 1820763900317940774475808447014539467341661334199964438841332038757189252978000356264359517713514401 * 6532259190047777417438601 := rfl
  have hBridge15 : (q11EdgeS004G027082F04LogP4 * (q11EdgeS004G027082F04LogY ^ 2)) = N3.frac (33443519788768457879940725432713728979475069165849885346379303013166833149718212285834284557966139027201514955625001) (11893701720759103942867942717097136297371272238058543463246852227234217596826187161249526907440867034303217002900747346793001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11893701720759103942867942717097136297371272238058543463246852227234217596826187161249526907440867034303217002900747346793001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11893701720759103942867942717097136297371272238058543463246852227234217596826187161249526907440867034303217002900747346793001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33443519788768457879940725432713728979475069165849885346379303013166833149718212285834284557966139027201514955625001 : Int) * 11893701720759103942867942717097136297371272238058543463246852227234217596826187161249526907440867034303217002900747346793001 = (33443519788768457879940725432713728979475069165849885346379303013166833149718212285834284557966139027201514955625001 : Int) * 11893701720759103942867942717097136297371272238058543463246852227234217596826187161249526907440867034303217002900747346793001 := rfl
  have hBridge19 : (q11EdgeS004G027082F04LogP4 * (q11EdgeS004G027082F04LogY ^ 2)) = q11EdgeS004G027082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F04LogY ^ 2) 4 q11EdgeS004G027082F04LogP4 q11EdgeS004G027082F04LogP5 q11EdgeS004G027082F04LogP4_exact hBridge19
theorem q11EdgeS004G027082F04LogP6_exact : (q11EdgeS004G027082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082F04LogP6 := by
  have hBridge1 : q11EdgeS004G027082F04LogP6 = N3.frac (4257693304572732330054181030943784820683117759301846785973784956426060036059805125761649665399694646476882622545987849372393440614821750001) (77692742369115720858967268504202748324758751373096652650510261376263570433649056521241691716991510469615960972032593339258202306217833508509174031601) := rfl
  have hBridge2 : q11EdgeS004G027082F04LogP5 = N3.frac (33443519788768457879940725432713728979475069165849885346379303013166833149718212285834284557966139027201514955625001) (11893701720759103942867942717097136297371272238058543463246852227234217596826187161249526907440867034303217002900747346793001) := rfl
  have hBridge3 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hInt4 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge8 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge10 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge9.trans hBridge8
  have hInt11 : (11893701720759103942867942717097136297371272238058543463246852227234217596826187161249526907440867034303217002900747346793001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77692742369115720858967268504202748324758751373096652650510261376263570433649056521241691716991510469615960972032593339258202306217833508509174031601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33443519788768457879940725432713728979475069165849885346379303013166833149718212285834284557966139027201514955625001 : Int) * (127309964126521741125001 : Int) * (77692742369115720858967268504202748324758751373096652650510261376263570433649056521241691716991510469615960972032593339258202306217833508509174031601 : Int) = (4257693304572732330054181030943784820683117759301846785973784956426060036059805125761649665399694646476882622545987849372393440614821750001 : Int) * 11893701720759103942867942717097136297371272238058543463246852227234217596826187161249526907440867034303217002900747346793001 * 6532259190047777417438601 := rfl
  have hBridge15 : (q11EdgeS004G027082F04LogP5 * (q11EdgeS004G027082F04LogY ^ 2)) = N3.frac (4257693304572732330054181030943784820683117759301846785973784956426060036059805125761649665399694646476882622545987849372393440614821750001) (77692742369115720858967268504202748324758751373096652650510261376263570433649056521241691716991510469615960972032593339258202306217833508509174031601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77692742369115720858967268504202748324758751373096652650510261376263570433649056521241691716991510469615960972032593339258202306217833508509174031601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77692742369115720858967268504202748324758751373096652650510261376263570433649056521241691716991510469615960972032593339258202306217833508509174031601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4257693304572732330054181030943784820683117759301846785973784956426060036059805125761649665399694646476882622545987849372393440614821750001 : Int) * 77692742369115720858967268504202748324758751373096652650510261376263570433649056521241691716991510469615960972032593339258202306217833508509174031601 = (4257693304572732330054181030943784820683117759301846785973784956426060036059805125761649665399694646476882622545987849372393440614821750001 : Int) * 77692742369115720858967268504202748324758751373096652650510261376263570433649056521241691716991510469615960972032593339258202306217833508509174031601 := rfl
  have hBridge19 : (q11EdgeS004G027082F04LogP5 * (q11EdgeS004G027082F04LogY ^ 2)) = q11EdgeS004G027082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F04LogY ^ 2) 5 q11EdgeS004G027082F04LogP5 q11EdgeS004G027082F04LogP6 q11EdgeS004G027082F04LogP5_exact hBridge19
def q11EdgeS004G027082F04LogPositive : QI := ⟨((4119628547017 : Rat) / 1099511627776), ((4119628547053 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082F04LogPositive_exact : logPos q11EdgeS004G027082F04LogArgument q11EdgeS004G027082F04LogK = q11EdgeS004G027082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082F04LogArgument q11EdgeS004G027082F04LogK q11EdgeS004G027082F04LogDown q11EdgeS004G027082F04LogUp q11EdgeS004G027082F04LogY q11EdgeS004G027082F04LogH0 q11EdgeS004G027082F04LogP6 q11EdgeS004G027082F04LogPositive
    q11EdgeS004G027082F04LogDown_exact q11EdgeS004G027082F04LogUp_exact q11EdgeS004G027082F04LogY_exact q11EdgeS004G027082F04LogH0_exact q11EdgeS004G027082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F04LogDown = N3.frac (1456316846525) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082F04LogUp = N3.frac (728158423263) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G027082F04LogY = N3.frac (356805218749) (2555828474301) := rfl
  have hBridge7 : q11EdgeS004G027082F04LogH0 = N3.frac (658453683613139307093987163707047198224277858106144335214710082984047506276818855656013530202195833020646718783827863285531316) (654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055) := rfl
  have hBridge8 : q11EdgeS004G027082F04LogP6 = N3.frac (4257693304572732330054181030943784820683117759301846785973784956426060036059805125761649665399694646476882622545987849372393440614821750001) (77692742369115720858967268504202748324758751373096652650510261376263570433649056521241691716991510469615960972032593339258202306217833508509174031601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1456316846525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1456316846524 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2555828474301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2555828474300 rfl
  have hInt15 : (0 : Int) * 2555828474301 ≤ (356805218749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356805218749 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G027082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (356805218749 : Int) * (658453683613139307093987163707047198224277858106144335214710082984047506276818855656013530202195833020646718783827863285531316 : Int) * (1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555 : Int) = (234939710617671007158280377449091049315281025524120012387251815041739013154508302340191763541098202401068129929112788003155267052069843684 : Int) * 2555828474301 * 654153594641750716857736849440342496355419973093219890478576872497881967825440293868723979909247686886676935159541104073615055 := rfl
  have hBridge21 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogH0) = N3.frac (234939710617671007158280377449091049315281025524120012387251815041739013154508302340191763541098202401068129929112788003155267052069843684) (1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (234939710617671007158280377449091049315281025524120012387251815041739013154508302340191763541098202401068129929112788003155267052069843684 : Int) * (1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555 : Int) = (469879421235342014316560754898182098630562051048240024774503630083478026309016604680383527082196404802136259858225576006310534104139687368 : Int) * 1 * 1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogH0)) = N3.frac (469879421235342014316560754898182098630562051048240024774503630083478026309016604680383527082196404802136259858225576006310534104139687368) (1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (77692742369115720858967268504202748324758751373096652650510261376263570433649056521241691716991510469615960972032593339258202306217833508509174031601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (198569323193517693025488115055593920657239243185799406561563789102440449717480121080753267539110601281328029548548023965120666087400725021810636166248472990385901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (356805218749 : Int) * (4257693304572732330054181030943784820683117759301846785973784956426060036059805125761649665399694646476882622545987849372393440614821750001 : Int) * (198569323193517693025488115055593920657239243185799406561563789102440449717480121080753267539110601281328029548548023965120666087400725021810636166248472990385901 : Int) = (1519167190904226441005606529767943480865825571719022171989058926357085784410525595943696864098040704853988326309117993907612903940264215560749795968749 : Int) * 2555828474301 * 77692742369115720858967268504202748324758751373096652650510261376263570433649056521241691716991510469615960972032593339258202306217833508509174031601 := rfl
  have hBridge31 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogP6) = N3.frac (1519167190904226441005606529767943480865825571719022171989058926357085784410525595943696864098040704853988326309117993907612903940264215560749795968749) (198569323193517693025488115055593920657239243185799406561563789102440449717480121080753267539110601281328029548548023965120666087400725021810636166248472990385901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2555828474301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (356805218749 : Int) * (356805218749 : Int) * (6532259190047777417438601 : Int) = (127309964126521741125001 : Int) * 2555828474301 * 2555828474301 := rfl
  have hBridge36 : (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) = N3.frac (127309964126521741125001) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G027082F04LogY ^ 2) = (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogY) := pow_two q11EdgeS004G027082F04LogY
  have hBridge38 : (q11EdgeS004G027082F04LogY ^ 2) = N3.frac (127309964126521741125001) (6532259190047777417438601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6532259190047777417438601 - (127309964126521741125001 : Int) * 1) * (6532259190047777417438601 : Int) = (6404949225921255676313600 : Int) * 1 * 6532259190047777417438601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G027082F04LogY ^ 2)) = N3.frac (6404949225921255676313600) (6532259190047777417438601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (198569323193517693025488115055593920657239243185799406561563789102440449717480121080753267539110601281328029548548023965120666087400725021810636166248472990385901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6532259190047777417438601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (194699321609546628895724241922604539766119920613022510698909502843875571185554174032759286575193001876695991022502623293882187399194544218736233065623294941593600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6404949225921255676313600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1519167190904226441005606529767943480865825571719022171989058926357085784410525595943696864098040704853988326309117993907612903940264215560749795968749 : Int) * 6532259190047777417438601 * (194699321609546628895724241922604539766119920613022510698909502843875571185554174032759286575193001876695991022502623293882187399194544218736233065623294941593600 : Int) = (1519167190904226441005606529767943480865825571719022171989058926357085784410525595943696864098040704853988326309117993907612903940264215560749795968749 : Int) * 198569323193517693025488115055593920657239243185799406561563789102440449717480121080753267539110601281328029548548023965120666087400725021810636166248472990385901 * (6404949225921255676313600 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogP6) / ((1 : Rat) - (q11EdgeS004G027082F04LogY ^ 2))) = N3.frac (1519167190904226441005606529767943480865825571719022171989058926357085784410525595943696864098040704853988326309117993907612903940264215560749795968749) (194699321609546628895724241922604539766119920613022510698909502843875571185554174032759286575193001876695991022502623293882187399194544218736233065623294941593600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (194699321609546628895724241922604539766119920613022510698909502843875571185554174032759286575193001876695991022502623293882187399194544218736233065623294941593600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (97349660804773314447862120961302269883059960306511255349454751421937785592777087016379643287596500938347995511251311646941093699597272109368116532811647470796800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1519167190904226441005606529767943480865825571719022171989058926357085784410525595943696864098040704853988326309117993907612903940264215560749795968749 : Int) * (97349660804773314447862120961302269883059960306511255349454751421937785592777087016379643287596500938347995511251311646941093699597272109368116532811647470796800 : Int) = (1519167190904226441005606529767943480865825571719022171989058926357085784410525595943696864098040704853988326309117993907612903940264215560749795968749 : Int) * 1 * 194699321609546628895724241922604539766119920613022510698909502843875571185554174032759286575193001876695991022502623293882187399194544218736233065623294941593600 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogP6) / ((1 : Rat) - (q11EdgeS004G027082F04LogY ^ 2)))) = N3.frac (1519167190904226441005606529767943480865825571719022171989058926357085784410525595943696864098040704853988326309117993907612903940264215560749795968749) (97349660804773314447862120961302269883059960306511255349454751421937785592777087016379643287596500938347995511251311646941093699597272109368116532811647470796800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G027082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G027082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G027082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G027082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((728158423263 : Int) * 1099511627776 - (1456316846525 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G027082F04LogUp - q11EdgeS004G027082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1456316846525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1456316846525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1456316846525 : Int) = (1 : Int) * 1099511627776 * (1456316846525 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G027082F04LogUp - q11EdgeS004G027082F04LogDown) / q11EdgeS004G027082F04LogDown) = N3.frac (1) (1456316846525) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (97349660804773314447862120961302269883059960306511255349454751421937785592777087016379643287596500938347995511251311646941093699597272109368116532811647470796800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (356948756284168819642161110191441656237886521123874602948000755213771880506849319060058692054520503440609316874588142705450676898523331067683093953642707392921600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((469879421235342014316560754898182098630562051048240024774503630083478026309016604680383527082196404802136259858225576006310534104139687368 : Int) * 97349660804773314447862120961302269883059960306511255349454751421937785592777087016379643287596500938347995511251311646941093699597272109368116532811647470796800 - (1519167190904226441005606529767943480865825571719022171989058926357085784410525595943696864098040704853988326309117993907612903940264215560749795968749 : Int) * 1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555) * (356948756284168819642161110191441656237886521123874602948000755213771880506849319060058692054520503440609316874588142705450676898523331067683093953642707392921600 : Int) = (100318461171684102340111258407657259339889556682055386471109417272889431635982630010907787167487760553119528965104675862951515648851022415453135722267040972334747 : Int) * 1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555 * 97349660804773314447862120961302269883059960306511255349454751421937785592777087016379643287596500938347995511251311646941093699597272109368116532811647470796800 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogP6) / ((1 : Rat) - (q11EdgeS004G027082F04LogY ^ 2))))) = N3.frac (100318461171684102340111258407657259339889556682055386471109417272889431635982630010907787167487760553119528965104675862951515648851022415453135722267040972334747) (356948756284168819642161110191441656237886521123874602948000755213771880506849319060058692054520503440609316874588142705450676898523331067683093953642707392921600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G027082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (356948756284168819642161110191441656237886521123874602948000755213771880506849319060058692054520503440609316874588142705450676898523331067683093953642707392921600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1361651444565463331764835778013006806327386936660288249771121044974410554911992336502299087732393277895390765665390559026529986948102306624157310309000806400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((100318461171684102340111258407657259339889556682055386471109417272889431635982630010907787167487760553119528965104675862951515648851022415453135722267040972334747 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 356948756284168819642161110191441656237886521123874602948000755213771880506849319060058692054520503440609316874588142705450676898523331067683093953642707392921600) * (1361651444565463331764835778013006806327386936660288249771121044974410554911992336502299087732393277895390765665390559026529986948102306624157310309000806400000000000000000000 : Int) = (5101808858052968945130673736755219766397655352036695580102729124116906465597939945290435470856803231264330940227331485188775394491495673088785045188584147731934662751828741219 : Int) * 356948756284168819642161110191441656237886521123874602948000755213771880506849319060058692054520503440609316874588142705450676898523331067683093953642707392921600 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogP6) / ((1 : Rat) - (q11EdgeS004G027082F04LogY ^ 2))))) + ((q11EdgeS004G027082F04LogK : Rat) * L2.lo)) = N3.frac (5101808858052968945130673736755219766397655352036695580102729124116906465597939945290435470856803231264330940227331485188775394491495673088785045188584147731934662751828741219) (1361651444565463331764835778013006806327386936660288249771121044974410554911992336502299087732393277895390765665390559026529986948102306624157310309000806400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (97349660804773314447862120961302269883059960306511255349454751421937785592777087016379643287596500938347995511251311646941093699597272109368116532811647470796800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1070846268852506458926483330574324968713659563371623808844002265641315641520547957180176076163561510321827950623764428116352030695569993203049281860928122178764800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((469879421235342014316560754898182098630562051048240024774503630083478026309016604680383527082196404802136259858225576006310534104139687368 : Int) * 97349660804773314447862120961302269883059960306511255349454751421937785592777087016379643287596500938347995511251311646941093699597272109368116532811647470796800 + (1519167190904226441005606529767943480865825571719022171989058926357085784410525595943696864098040704853988326309117993907612903940264215560749795968749 : Int) * 1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555) * (1070846268852506458926483330574324968713659563371623808844002265641315641520547957180176076163561510321827950623764428116352030695569993203049281860928122178764800 : Int) = (300955383548473985220226756925095121674563426625214321991146739602427591287803777289754924613224612669515482402101770767655142812520551133045219909137618428316719 : Int) * 1671904383751740543342082612772857108178966682862946664329367444762005876681274636972069894353145092016288875872696644047764622010234201555 * 97349660804773314447862120961302269883059960306511255349454751421937785592777087016379643287596500938347995511251311646941093699597272109368116532811647470796800 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogP6) / ((1 : Rat) - (q11EdgeS004G027082F04LogY ^ 2))))) = N3.frac (300955383548473985220226756925095121674563426625214321991146739602427591287803777289754924613224612669515482402101770767655142812520551133045219909137618428316719) (1070846268852506458926483330574324968713659563371623808844002265641315641520547957180176076163561510321827950623764428116352030695569993203049281860928122178764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1070846268852506458926483330574324968713659563371623808844002265641315641520547957180176076163561510321827950623764428116352030695569993203049281860928122178764800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1456316846525 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1070846268852506458926483330574324968713659563371623808844002265641315641520547957180176076163561510321827950623764428116352030695569993203049281860928122178764800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((300955383548473985220226756925095121674563426625214321991146739602427591287803777289754924613224612669515482402101770767655142812520551133045219909137618428316719 : Int) * 1456316846525 + (1 : Int) * 1070846268852506458926483330574324968713659563371623808844002265641315641520547957180176076163561510321827950623764428116352030695569993203049281860928122178764800) * (1070846268852506458926483330574324968713659563371623808844002265641315641520547957180176076163561510321827950623764428116352030695569993203049281860928122178764800 : Int) = (300955383549209296544412639489368428847672127108399965103386863462752652197640055228310407091958878286070790766384944801182114772381195189461451094850708716473391 : Int) * 1070846268852506458926483330574324968713659563371623808844002265641315641520547957180176076163561510321827950623764428116352030695569993203049281860928122178764800 * 1456316846525 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogP6) / ((1 : Rat) - (q11EdgeS004G027082F04LogY ^ 2))))) + ((q11EdgeS004G027082F04LogUp - q11EdgeS004G027082F04LogDown) / q11EdgeS004G027082F04LogDown)) = N3.frac (300955383549209296544412639489368428847672127108399965103386863462752652197640055228310407091958878286070790766384944801182114772381195189461451094850708716473391) (1070846268852506458926483330574324968713659563371623808844002265641315641520547957180176076163561510321827950623764428116352030695569993203049281860928122178764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G027082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1070846268852506458926483330574324968713659563371623808844002265641315641520547957180176076163561510321827950623764428116352030695569993203049281860928122178764800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4084954333696389995294507334039020418982160809980864749313363134923231664735977009506897263197179833686172296996171677079589960844306919872471930927002419200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((300955383549209296544412639489368428847672127108399965103386863462752652197640055228310407091958878286070790766384944801182114772381195189461451094850708716473391 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1070846268852506458926483330574324968713659563371623808844002265641315641520547957180176076163561510321827950623764428116352030695569993203049281860928122178764800) * (4084954333696389995294507334039020418982160809980864749313363134923231664735977009506897263197179833686172296996171677079589960844306919872471930927002419200000000000000000000 : Int) = (15305426574289205409951931395548020074654681272613632236423402328485296104000210890115514267021010647515424324938772122665083765486461163567517107922653366983815143991664204503 : Int) * 1070846268852506458926483330574324968713659563371623808844002265641315641520547957180176076163561510321827950623764428116352030695569993203049281860928122178764800 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogP6) / ((1 : Rat) - (q11EdgeS004G027082F04LogY ^ 2))))) + ((q11EdgeS004G027082F04LogUp - q11EdgeS004G027082F04LogDown) / q11EdgeS004G027082F04LogDown)) + ((q11EdgeS004G027082F04LogK : Rat) * L2.hi)) = N3.frac (15305426574289205409951931395548020074654681272613632236423402328485296104000210890115514267021010647515424324938772122665083765486461163567517107922653366983815143991664204503) (4084954333696389995294507334039020418982160809980864749313363134923231664735977009506897263197179833686172296996171677079589960844306919872471930927002419200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1361651444565463331764835778013006806327386936660288249771121044974410554911992336502299087732393277895390765665390559026529986948102306624157310309000806400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4119628547017 : Int) * 1361651444565463331764835778013006806327386936660288249771121044974410554911992336502299087732393277895390765665390559026529986948102306624157310309000806400000000000000000000 ≤ (5101808858052968945130673736755219766397655352036695580102729124116906465597939945290435470856803231264330940227331485188775394491495673088785045188584147731934662751828741219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016784512442470817964220938671935939535581233934923242620902233010212864973766970688801470974522937361760878352964555010271683167408225158085798775825031140814778483756498944 rfl
  have hInt114 : (5101808858052968945130673736755219766397655352036695580102729124116906465597939945290435470856803231264330940227331485188775394491495673088785045188584147731934662751828741219 : Int) * 1099511627776 < ((4119628547017 : Int)+1) * 1361651444565463331764835778013006806327386936660288249771121044974410554911992336502299087732393277895390765665390559026529986948102306624157310309000806400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344866932122992513800614839341070866791805702725365007150218811964197689938225365813497616757870340533629887312426004016258303780694081466071511533175775259185221516243501055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogP6) / ((1 : Rat) - (q11EdgeS004G027082F04LogY ^ 2))))) + ((q11EdgeS004G027082F04LogK : Rat) * L2.lo))) = N3.frac (4119628547017) 1099511627776 := root129_rdn_cert (4119628547017 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4084954333696389995294507334039020418982160809980864749313363134923231664735977009506897263197179833686172296996171677079589960844306919872471930927002419200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4119628547053 : Int)-1) * 4084954333696389995294507334039020418982160809980864749313363134923231664735977009506897263197179833686172296996171677079589960844306919872471930927002419200000000000000000000 < (15305426574289205409951931395548020074654681272613632236423402328485296104000210890115514267021010647515424324938772122665083765486461163567517107922653366983815143991664204503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3341749669213113270755160532654228820992683061387984361563869233950707971615797045989741009790984363103138072471673312452674943746796674304589754796656218554535668285679075327 rfl
  have hInt118 : (15305426574289205409951931395548020074654681272613632236423402328485296104000210890115514267021010647515424324938772122665083765486461163567517107922653366983815143991664204503 : Int) * 1099511627776 ≤ (4119628547053 : Int) * 4084954333696389995294507334039020418982160809980864749313363134923231664735977009506897263197179833686172296996171677079589960844306919872471930927002419200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 743204664483276724539346801384791597989477748592880387749493900972523693120179963517156253406195470583034224524498364626915017097510245567882176130346200645464331714320924672 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogP6) / ((1 : Rat) - (q11EdgeS004G027082F04LogY ^ 2))))) + ((q11EdgeS004G027082F04LogUp - q11EdgeS004G027082F04LogDown) / q11EdgeS004G027082F04LogDown)) + ((q11EdgeS004G027082F04LogK : Rat) * L2.hi))) = N3.frac (4119628547053) 1099511627776 := root129_rup_cert (4119628547053 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G027082F04LogPositive.lo = N3.frac (4119628547017) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G027082F04LogPositive.hi = N3.frac (4119628547053) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4119628547017 : Int) * 1099511627776 = (4119628547017 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogP6) / ((1 : Rat) - (q11EdgeS004G027082F04LogY ^ 2))))) + ((q11EdgeS004G027082F04LogK : Rat) * L2.lo))) = q11EdgeS004G027082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4119628547053 : Int) * 1099511627776 = (4119628547053 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082F04LogY * q11EdgeS004G027082F04LogP6) / ((1 : Rat) - (q11EdgeS004G027082F04LogY ^ 2))))) + ((q11EdgeS004G027082F04LogUp - q11EdgeS004G027082F04LogDown) / q11EdgeS004G027082F04LogDown)) + ((q11EdgeS004G027082F04LogK : Rat) * L2.hi))) = q11EdgeS004G027082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G027082F04LogValue : QI := ⟨((4119628547017 : Rat) / 1099511627776), ((4119628547053 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082F04LogValue_exact : logI q11EdgeS004G027082F04LogArgument = q11EdgeS004G027082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082F04LogArgument q11EdgeS004G027082F04LogK q11EdgeS004G027082F04LogPositive q11EdgeS004G027082F04LogValue q11EdgeS004G027082F04LogK_exact q11EdgeS004G027082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F04LogArgument = N3.frac (1568524858479453491715862841105951335096040201) (37007127871676469940066328070505530025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt7 : (0 : Int) * 37007127871676469940066328070505530025000000 < (1568524858479453491715862841105951335096040201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568524858479453491715862841105951335096040200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082F04LogPositive.lo = N3.frac (4119628547017) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G027082F04LogPositive.hi = N3.frac (4119628547053) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G027082F04LogValue.lo = N3.frac (4119628547017) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G027082F04LogValue.hi = N3.frac (4119628547053) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4119628547017 : Int) * 1099511627776 = (4119628547017 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G027082F04LogPositive.lo = q11EdgeS004G027082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4119628547053 : Int) * 1099511627776 = (4119628547053 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G027082F04LogPositive.hi = q11EdgeS004G027082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082F04AtanMagnitude : Rat := ((39244348911754034015101 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082F04AtanReduced : Rat := ((5329722035150000000000 : Rat) / 39244348911754034015101)
def q11EdgeS004G027082F04AtanRatio : Rat := ((-17925460771154034015101 : Rat) / 162307117682166136060404)
def q11EdgeS004G027082F04AtanDown : Rat := ((-121431843733 : Rat) / 1099511627776)
def q11EdgeS004G027082F04AtanUp : Rat := ((-30357960933 : Rat) / 274877906944)
def q11EdgeS004G027082F04AtanIndex : Nat := 1
theorem q11EdgeS004G027082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082F04AtanArgument = q11EdgeS004G027082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082F04AtanArgument = N3.frac (39244348911754034015101) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (0 : Int) * 5329722035150000000000 ≤ (39244348911754034015101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39244348911754034015101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082F04AtanMagnitude = N3.frac (39244348911754034015101) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39244348911754034015101 : Int) * 5329722035150000000000 = (39244348911754034015101 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082F04AtanArgument = q11EdgeS004G027082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082F04AtanMagnitude = q11EdgeS004G027082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G027082F04AtanMagnitude = N3.frac (39244348911754034015101) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (1 : Int) * 5329722035150000000000 < (39244348911754034015101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33914626876604034015100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39244348911754034015101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39244348911754034015101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5329722035150000000000 * (39244348911754034015101 : Int) = (5329722035150000000000 : Int) * 1 * (39244348911754034015101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082F04AtanMagnitude) = N3.frac (5329722035150000000000) (39244348911754034015101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082F04AtanReduced = N3.frac (5329722035150000000000) (39244348911754034015101) := rfl
  have hInt14 : (39244348911754034015101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39244348911754034015101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5329722035150000000000 : Int) * 39244348911754034015101 = (5329722035150000000000 : Int) * 39244348911754034015101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082F04AtanMagnitude) = q11EdgeS004G027082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082F04AtanIndex_exact : atIdx q11EdgeS004G027082F04AtanReduced = q11EdgeS004G027082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G027082F04AtanReduced = N3.frac (5329722035150000000000) (39244348911754034015101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (39244348911754034015101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39244348911754034015100 rfl
  have hInt12 : (1 : Int) * 39244348911754034015101 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3393427369445965984899 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (39244348911754034015101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39244348911754034015100 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5329722035150000000000 : Int) * 8 < (3 : Int) * 39244348911754034015101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75095270454062102045302 rfl
  have hBridge25 : q11EdgeS004G027082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G027082F04AtanIndex]
theorem q11EdgeS004G027082F04AtanRatio_exact : (q11EdgeS004G027082F04AtanReduced - (q11EdgeS004G027082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082F04AtanReduced * ((q11EdgeS004G027082F04AtanIndex : Rat) / 4)) = q11EdgeS004G027082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G027082F04AtanReduced = N3.frac (5329722035150000000000) (39244348911754034015101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G027082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G027082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G027082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (39244348911754034015101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156977395647016136060404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5329722035150000000000 : Int) * 4 - (1 : Int) * 39244348911754034015101) * (156977395647016136060404 : Int) = (-17925460771154034015101 : Int) * 39244348911754034015101 * 4 := rfl
  have hBridge16 : (q11EdgeS004G027082F04AtanReduced - ((q11EdgeS004G027082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-17925460771154034015101) (156977395647016136060404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (39244348911754034015101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39244348911754034015101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5329722035150000000000 : Int) * (1 : Int) * (39244348911754034015101 : Int) = (1332430508787500000000 : Int) * 39244348911754034015101 * 4 := rfl
  have hBridge22 : (q11EdgeS004G027082F04AtanReduced * ((q11EdgeS004G027082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1332430508787500000000) (39244348911754034015101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39244348911754034015101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39244348911754034015101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 39244348911754034015101 + (1332430508787500000000 : Int) * 1) * (39244348911754034015101 : Int) = (40576779420541534015101 : Int) * 1 * 39244348911754034015101 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082F04AtanReduced * ((q11EdgeS004G027082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (40576779420541534015101) (39244348911754034015101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (156977395647016136060404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39244348911754034015101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162307117682166136060404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40576779420541534015101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-17925460771154034015101 : Int) * 39244348911754034015101 * (162307117682166136060404 : Int) = (-17925460771154034015101 : Int) * 156977395647016136060404 * (40576779420541534015101 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082F04AtanReduced - ((q11EdgeS004G027082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082F04AtanReduced * ((q11EdgeS004G027082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-17925460771154034015101) (162307117682166136060404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082F04AtanRatio = N3.frac (-17925460771154034015101) (162307117682166136060404) := rfl
  have hInt35 : (162307117682166136060404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (162307117682166136060404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-17925460771154034015101 : Int) * 162307117682166136060404 = (-17925460771154034015101 : Int) * 162307117682166136060404 := rfl
  have hBridge38 : ((q11EdgeS004G027082F04AtanReduced - ((q11EdgeS004G027082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082F04AtanReduced * ((q11EdgeS004G027082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082F04AtanDown_exact : rdn q11EdgeS004G027082F04AtanRatio = q11EdgeS004G027082F04AtanDown := by
  have hBridge1 : q11EdgeS004G027082F04AtanRatio = N3.frac (-17925460771154034015101) (162307117682166136060404) := rfl
  have hInt2 : 0 < (162307117682166136060404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-121431843733 : Int) * 162307117682166136060404 ≤ (-17925460771154034015101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8035229058821301802756 rfl
  have hInt4 : (-17925460771154034015101 : Int) * 1099511627776 < ((-121431843733 : Int)+1) * 162307117682166136060404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154271888623344834257647 rfl
  have hBridge5 : (rdn q11EdgeS004G027082F04AtanRatio) = N3.frac (-121431843733) 1099511627776 := root129_rdn_cert (-121431843733 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-121431843733 : Int) * 1099511627776 = (-121431843733 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082F04AtanRatio) = q11EdgeS004G027082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082F04AtanUp_exact : rup q11EdgeS004G027082F04AtanRatio = q11EdgeS004G027082F04AtanUp := by
  have hBridge1 : q11EdgeS004G027082F04AtanRatio = N3.frac (-17925460771154034015101) (162307117682166136060404) := rfl
  have hInt2 : 0 < (162307117682166136060404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-121431843732 : Int)-1) * 162307117682166136060404 < (-17925460771154034015101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8035229058821301802755 rfl
  have hInt4 : (-17925460771154034015101 : Int) * 1099511627776 ≤ (-121431843732 : Int) * 162307117682166136060404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154271888623344834257648 rfl
  have hBridge5 : (rup q11EdgeS004G027082F04AtanRatio) = N3.frac (-121431843732) 1099511627776 := root129_rup_cert (-121431843732 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082F04AtanUp = N3.frac (-30357960933) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-121431843732 : Int) * 274877906944 = (-30357960933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082F04AtanRatio) = q11EdgeS004G027082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082F04AtanH0 : Rat := ((8911381180550106790215100383895664417576515869373645515082352177988746205013011583978755070468650651169607125576904760690493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G027082F04AtanH1 : Rat := ((2449165856320802423002435309289004672019622496306268147362118683934753575952516140329001339209151323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G027082F04AtanH2 : Rat := ((1213857535587756528271397177329228710760640131020551722398979143438484756813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G027082F04AtanH3 : Rat := ((143329723987078248878100508483822522869474910731919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G027082F04AtanH4 : Rat := ((13165472781709359339390335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G027082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082F04AtanP1 : Rat := ((14745692672395731375289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G027082F04AtanP2 : Rat := ((217435452388745166065515581685804123359833521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G027082F04AtanP3 : Rat := ((3206236357007770521138080189598236442471863256574712042687413262569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G027082F04AtanP4 : Rat := ((47278175955498265943663688373096770452779579568408176365576598000531155720294328835257441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G027082F04AtanP5 : Rat := ((697149452751226835826213474918805352807593872392280171194147806880784207776659048194898637145015988639300775449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G027082F04AtanP6 : Rat := ((10279951576998459703771559823141395160916234139962392810273217005860115343270882651420301275627862235592721653458361305351756936479761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G027082F04AtanH6_exact : hsum (-q11EdgeS004G027082F04AtanDown ^ 2) 6 0 = q11EdgeS004G027082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge8 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (-14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082F04AtanH5_exact : hsum (-q11EdgeS004G027082F04AtanDown ^ 2) 5 1 = q11EdgeS004G027082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge8 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (-14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14745692672395731375289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH6)) = q11EdgeS004G027082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F04AtanDown ^ 2) 5 0 q11EdgeS004G027082F04AtanH6 q11EdgeS004G027082F04AtanH5 q11EdgeS004G027082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_35f7ab402ba52229 : q11EdgeS004G027082F04AtanH4 = N3.frac (13165472781709359339390335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanH4_exact : hsum (-q11EdgeS004G027082F04AtanDown ^ 2) 4 2 = q11EdgeS004G027082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge8 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (-14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F04AtanH4 = N3.frac (13165472781709359339390335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35f7ab402ba52229
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14745692672395731375289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14745692672395731375289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH5) = N3.frac (-14745692672395731375289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14745692672395731375289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13165472781709359339390335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH5)) = N3.frac (13165472781709359339390335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13165472781709359339390335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13165472781709359339390335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH5)) = q11EdgeS004G027082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F04AtanDown ^ 2) 4 1 q11EdgeS004G027082F04AtanH5 q11EdgeS004G027082F04AtanH4 q11EdgeS004G027082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0dc9f5e5b1df7085 : q11EdgeS004G027082F04AtanH3 = N3.frac (143329723987078248878100508483822522869474910731919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanH3_exact : hsum (-q11EdgeS004G027082F04AtanDown ^ 2) 3 3 = q11EdgeS004G027082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge8 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (-14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F04AtanH3 = N3.frac (143329723987078248878100508483822522869474910731919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0dc9f5e5b1df7085
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F04AtanH4 = N3.frac (13165472781709359339390335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35f7ab402ba52229
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14745692672395731375289 : Int) * (13165472781709359339390335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-194134015525877146294898565012785153780344431815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH4) = N3.frac (-194134015525877146294898565012785153780344431815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-194134015525877146294898565012785153780344431815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143329723987078248878100508483822522869474910731919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH4)) = N3.frac (143329723987078248878100508483822522869474910731919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143329723987078248878100508483822522869474910731919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143329723987078248878100508483822522869474910731919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH4)) = q11EdgeS004G027082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F04AtanDown ^ 2) 3 2 q11EdgeS004G027082F04AtanH4 q11EdgeS004G027082F04AtanH3 q11EdgeS004G027082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bc9b68ab1ad6ba66 : q11EdgeS004G027082F04AtanH2 = N3.frac (1213857535587756528271397177329228710760640131020551722398979143438484756813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanH2_exact : hsum (-q11EdgeS004G027082F04AtanDown ^ 2) 2 4 = q11EdgeS004G027082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge8 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (-14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F04AtanH2 = N3.frac (1213857535587756528271397177329228710760640131020551722398979143438484756813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc9b68ab1ad6ba66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F04AtanH3 = N3.frac (143329723987078248878100508483822522869474910731919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0dc9f5e5b1df7085
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14745692672395731375289 : Int) * (143329723987078248878100508483822522869474910731919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2113496060732762425965598137122764141561241902850443115858790811460149591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH3) = N3.frac (-2113496060732762425965598137122764141561241902850443115858790811460149591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2113496060732762425965598137122764141561241902850443115858790811460149591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213857535587756528271397177329228710760640131020551722398979143438484756813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH3)) = N3.frac (1213857535587756528271397177329228710760640131020551722398979143438484756813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213857535587756528271397177329228710760640131020551722398979143438484756813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213857535587756528271397177329228710760640131020551722398979143438484756813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH3)) = q11EdgeS004G027082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F04AtanDown ^ 2) 2 3 q11EdgeS004G027082F04AtanH3 q11EdgeS004G027082F04AtanH2 q11EdgeS004G027082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ae7774506cc2cd07 : q11EdgeS004G027082F04AtanH1 = N3.frac (2449165856320802423002435309289004672019622496306268147362118683934753575952516140329001339209151323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanH1_exact : hsum (-q11EdgeS004G027082F04AtanDown ^ 2) 1 5 = q11EdgeS004G027082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge8 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (-14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F04AtanH1 = N3.frac (2449165856320802423002435309289004672019622496306268147362118683934753575952516140329001339209151323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae7774506cc2cd07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F04AtanH2 = N3.frac (1213857535587756528271397177329228710760640131020551722398979143438484756813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc9b68ab1ad6ba66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14745692672395731375289 : Int) * (1213857535587756528271397177329228710760640131020551722398979143438484756813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17899170167848722163814761336828020346501227015665801926714373099910207324123694947519871202593957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH2) = N3.frac (-17899170167848722163814761336828020346501227015665801926714373099910207324123694947519871202593957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17899170167848722163814761336828020346501227015665801926714373099910207324123694947519871202593957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449165856320802423002435309289004672019622496306268147362118683934753575952516140329001339209151323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH2)) = N3.frac (2449165856320802423002435309289004672019622496306268147362118683934753575952516140329001339209151323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449165856320802423002435309289004672019622496306268147362118683934753575952516140329001339209151323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449165856320802423002435309289004672019622496306268147362118683934753575952516140329001339209151323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH2)) = q11EdgeS004G027082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F04AtanDown ^ 2) 1 4 q11EdgeS004G027082F04AtanH2 q11EdgeS004G027082F04AtanH1 q11EdgeS004G027082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b189bc199c4d67c : q11EdgeS004G027082F04AtanH0 = N3.frac (8911381180550106790215100383895664417576515869373645515082352177988746205013011583978755070468650651169607125576904760690493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanH0_exact : hsum (-q11EdgeS004G027082F04AtanDown ^ 2) 0 6 = q11EdgeS004G027082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge8 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (-14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F04AtanH0 = N3.frac (8911381180550106790215100383895664417576515869373645515082352177988746205013011583978755070468650651169607125576904760690493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b189bc199c4d67c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F04AtanH1 = N3.frac (2449165856320802423002435309289004672019622496306268147362118683934753575952516140329001339209151323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae7774506cc2cd07
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14745692672395731375289 : Int) * (2449165856320802423002435309289004672019622496306268147362118683934753575952516140329001339209151323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-36114647021031472942659547094771726975914702779613956875882492424597805275343155412966078647026934755797365308665303857347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH1) = N3.frac (-36114647021031472942659547094771726975914702779613956875882492424597805275343155412966078647026934755797365308665303857347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-36114647021031472942659547094771726975914702779613956875882492424597805275343155412966078647026934755797365308665303857347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911381180550106790215100383895664417576515869373645515082352177988746205013011583978755070468650651169607125576904760690493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH1)) = N3.frac (8911381180550106790215100383895664417576515869373645515082352177988746205013011583978755070468650651169607125576904760690493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911381180550106790215100383895664417576515869373645515082352177988746205013011583978755070468650651169607125576904760690493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911381180550106790215100383895664417576515869373645515082352177988746205013011583978755070468650651169607125576904760690493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082F04AtanDown ^ 2)) * q11EdgeS004G027082F04AtanH1)) = q11EdgeS004G027082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F04AtanDown ^ 2) 0 5 q11EdgeS004G027082F04AtanH1 q11EdgeS004G027082F04AtanH0 q11EdgeS004G027082F04AtanH1_exact hBridge33
theorem q11EdgeS004G027082F04AtanP0_exact : (q11EdgeS004G027082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G027082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_138bf5d2978a334d : q11EdgeS004G027082F04AtanP1 = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanP1_exact : (q11EdgeS004G027082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G027082F04AtanP1 = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_138bf5d2978a334d
  have hBridge2 : q11EdgeS004G027082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge10 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14745692672395731375289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F04AtanP0 * (q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14745692672395731375289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14745692672395731375289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F04AtanP0 * (q11EdgeS004G027082F04AtanDown ^ 2)) = q11EdgeS004G027082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F04AtanDown ^ 2) 0 q11EdgeS004G027082F04AtanP0 q11EdgeS004G027082F04AtanP1 q11EdgeS004G027082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e68f9a4f11ae0b15 : q11EdgeS004G027082F04AtanP2 = N3.frac (217435452388745166065515581685804123359833521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanP2_exact : (q11EdgeS004G027082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G027082F04AtanP2 = N3.frac (217435452388745166065515581685804123359833521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e68f9a4f11ae0b15
  have hBridge2 : q11EdgeS004G027082F04AtanP1 = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_138bf5d2978a334d
  have hBridge3 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge10 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14745692672395731375289 : Int) * (14745692672395731375289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (217435452388745166065515581685804123359833521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F04AtanP1 * (q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (217435452388745166065515581685804123359833521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217435452388745166065515581685804123359833521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (217435452388745166065515581685804123359833521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F04AtanP1 * (q11EdgeS004G027082F04AtanDown ^ 2)) = q11EdgeS004G027082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F04AtanDown ^ 2) 1 q11EdgeS004G027082F04AtanP1 q11EdgeS004G027082F04AtanP2 q11EdgeS004G027082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a823ad27ce2cee8c : q11EdgeS004G027082F04AtanP3 = N3.frac (3206236357007770521138080189598236442471863256574712042687413262569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanP3_exact : (q11EdgeS004G027082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G027082F04AtanP3 = N3.frac (3206236357007770521138080189598236442471863256574712042687413262569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a823ad27ce2cee8c
  have hBridge2 : q11EdgeS004G027082F04AtanP2 = N3.frac (217435452388745166065515581685804123359833521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e68f9a4f11ae0b15
  have hBridge3 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge10 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217435452388745166065515581685804123359833521 : Int) * (14745692672395731375289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3206236357007770521138080189598236442471863256574712042687413262569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F04AtanP2 * (q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (3206236357007770521138080189598236442471863256574712042687413262569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3206236357007770521138080189598236442471863256574712042687413262569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3206236357007770521138080189598236442471863256574712042687413262569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F04AtanP2 * (q11EdgeS004G027082F04AtanDown ^ 2)) = q11EdgeS004G027082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F04AtanDown ^ 2) 2 q11EdgeS004G027082F04AtanP2 q11EdgeS004G027082F04AtanP3 q11EdgeS004G027082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7fe44ca1829f1b7e : q11EdgeS004G027082F04AtanP4 = N3.frac (47278175955498265943663688373096770452779579568408176365576598000531155720294328835257441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanP4_exact : (q11EdgeS004G027082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G027082F04AtanP4 = N3.frac (47278175955498265943663688373096770452779579568408176365576598000531155720294328835257441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7fe44ca1829f1b7e
  have hBridge2 : q11EdgeS004G027082F04AtanP3 = N3.frac (3206236357007770521138080189598236442471863256574712042687413262569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a823ad27ce2cee8c
  have hBridge3 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge10 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3206236357007770521138080189598236442471863256574712042687413262569 : Int) * (14745692672395731375289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47278175955498265943663688373096770452779579568408176365576598000531155720294328835257441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F04AtanP3 * (q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (47278175955498265943663688373096770452779579568408176365576598000531155720294328835257441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47278175955498265943663688373096770452779579568408176365576598000531155720294328835257441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47278175955498265943663688373096770452779579568408176365576598000531155720294328835257441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F04AtanP3 * (q11EdgeS004G027082F04AtanDown ^ 2)) = q11EdgeS004G027082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F04AtanDown ^ 2) 3 q11EdgeS004G027082F04AtanP3 q11EdgeS004G027082F04AtanP4 q11EdgeS004G027082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8da066817e256069 : q11EdgeS004G027082F04AtanP5 = N3.frac (697149452751226835826213474918805352807593872392280171194147806880784207776659048194898637145015988639300775449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanP5_exact : (q11EdgeS004G027082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G027082F04AtanP5 = N3.frac (697149452751226835826213474918805352807593872392280171194147806880784207776659048194898637145015988639300775449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8da066817e256069
  have hBridge2 : q11EdgeS004G027082F04AtanP4 = N3.frac (47278175955498265943663688373096770452779579568408176365576598000531155720294328835257441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7fe44ca1829f1b7e
  have hBridge3 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge10 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47278175955498265943663688373096770452779579568408176365576598000531155720294328835257441 : Int) * (14745692672395731375289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (697149452751226835826213474918805352807593872392280171194147806880784207776659048194898637145015988639300775449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F04AtanP4 * (q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (697149452751226835826213474918805352807593872392280171194147806880784207776659048194898637145015988639300775449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (697149452751226835826213474918805352807593872392280171194147806880784207776659048194898637145015988639300775449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (697149452751226835826213474918805352807593872392280171194147806880784207776659048194898637145015988639300775449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F04AtanP4 * (q11EdgeS004G027082F04AtanDown ^ 2)) = q11EdgeS004G027082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F04AtanDown ^ 2) 4 q11EdgeS004G027082F04AtanP4 q11EdgeS004G027082F04AtanP5 q11EdgeS004G027082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea5e889d33cb5f2a : q11EdgeS004G027082F04AtanP6 = N3.frac (10279951576998459703771559823141395160916234139962392810273217005860115343270882651420301275627862235592721653458361305351756936479761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanP6_exact : (q11EdgeS004G027082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G027082F04AtanP6 = N3.frac (10279951576998459703771559823141395160916234139962392810273217005860115343270882651420301275627862235592721653458361305351756936479761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea5e889d33cb5f2a
  have hBridge2 : q11EdgeS004G027082F04AtanP5 = N3.frac (697149452751226835826213474918805352807593872392280171194147806880784207776659048194898637145015988639300775449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8da066817e256069
  have hBridge3 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121431843733 : Int) * (-121431843733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14745692672395731375289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F04AtanDown ^ 2) = (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanDown) := pow_two q11EdgeS004G027082F04AtanDown
  have hBridge10 : (q11EdgeS004G027082F04AtanDown ^ 2) = N3.frac (14745692672395731375289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (697149452751226835826213474918805352807593872392280171194147806880784207776659048194898637145015988639300775449 : Int) * (14745692672395731375289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10279951576998459703771559823141395160916234139962392810273217005860115343270882651420301275627862235592721653458361305351756936479761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F04AtanP5 * (q11EdgeS004G027082F04AtanDown ^ 2)) = N3.frac (10279951576998459703771559823141395160916234139962392810273217005860115343270882651420301275627862235592721653458361305351756936479761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10279951576998459703771559823141395160916234139962392810273217005860115343270882651420301275627862235592721653458361305351756936479761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10279951576998459703771559823141395160916234139962392810273217005860115343270882651420301275627862235592721653458361305351756936479761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F04AtanP5 * (q11EdgeS004G027082F04AtanDown ^ 2)) = q11EdgeS004G027082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F04AtanDown ^ 2) 5 q11EdgeS004G027082F04AtanP5 q11EdgeS004G027082F04AtanP6 q11EdgeS004G027082F04AtanP5_exact hBridge19
def q11EdgeS004G027082F04AtanSeries : QI := ⟨((-17006722107627492428713922754752065531558284382089888739141720471460867460664675836966066835115945666806570548175991203245521798766155238825851809564464763538317 : Rat) / (45045 * 2 ^ 520)), ((-17006722107478222452893716359429285991666659772438039336850392648136176085587229697546594014214377860800485198054915101606425434152087446638168537378899451016307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G027082F04AtanShifted : QI := ⟨((1990320038382229167080465565313667810050945240989265472011716355438014897061076686053483461777110941969981920317868005151151812659871932364871929505446741478096269770063440899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1990320038396464661324986821371727774660375967149932010227661555062996449875905534504953418518226056456098906510063069893054037864406181426262370649914338365927709465838785533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G027082F04AtanPositive : QI := ⟨((21171052940064032268647981806493670682269056846781994547660120771609620704308796118103652529181661295030577919487790024517175177595325913980841401328700605777557210266307226627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21171052940078267762966228002518071502145859637889460687781865291716607183844762396393067659352300692179053356334395265638508248143123134741536938133722906430432241724714292221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G027082F04AtanValue : QI := ⟨((98668352979 : Rat) / 68719476736), ((789346823833 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_309c2e8b230609cc : q11EdgeS004G027082F04AtanSeries.lo = N3.frac (-17006722107627492428713922754752065531558284382089888739141720471460867460664675836966066835115945666806570548175991203245521798766155238825851809564464763538317) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87666b98554be162 : q11EdgeS004G027082F04AtanSeries.hi = N3.frac (-17006722107478222452893716359429285991666659772438039336850392648136176085587229697546594014214377860800485198054915101606425434152087446638168537378899451016307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanSeries_exact : atser q11EdgeS004G027082F04AtanRatio = q11EdgeS004G027082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082F04AtanRatio q11EdgeS004G027082F04AtanDown q11EdgeS004G027082F04AtanUp q11EdgeS004G027082F04AtanH0 q11EdgeS004G027082F04AtanP6 q11EdgeS004G027082F04AtanSeries
    q11EdgeS004G027082F04AtanDown_exact q11EdgeS004G027082F04AtanUp_exact q11EdgeS004G027082F04AtanH0_exact q11EdgeS004G027082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F04AtanDown = N3.frac (-121431843733) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082F04AtanUp = N3.frac (-30357960933) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G027082F04AtanH0 = N3.frac (8911381180550106790215100383895664417576515869373645515082352177988746205013011583978755070468650651169607125576904760690493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2b189bc199c4d67c
  have hBridge7 : q11EdgeS004G027082F04AtanP6 = N3.frac (10279951576998459703771559823141395160916234139962392810273217005860115343270882651420301275627862235592721653458361305351756936479761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea5e889d33cb5f2a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-121431843733 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121431843732 rfl
  have hBridge11 : q11EdgeS004G027082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-121431843733 : Int) * (8911381180550106790215100383895664417576515869373645515082352177988746205013011583978755070468650651169607125576904760690493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1082125446961757626725862283274126631331359933620375162776016484303601631399736803897426992109030588948196426152058006373991707154730369 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanH0) = N3.frac (-1082125446961757626725862283274126631331359933620375162776016484303601631399736803897426992109030588948196426152058006373991707154730369) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G027082F04AtanDown) = N3.frac (121431843733) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-121431843733) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (121431843733 : Int) * (10279951576998459703771559823141395160916234139962392810273217005860115343270882651420301275627862235592721653458361305351756936479761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1248313473480883875930085523173367014343982533186752934233860004490803671621425475216250735005823128453347406454921109053728444907609144869187813 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G027082F04AtanDown) * q11EdgeS004G027082F04AtanP6) = N3.frac (1248313473480883875930085523173367014343982533186752934233860004490803671621425475216250735005823128453347406454921109053728444907609144869187813) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1248313473480883875930085523173367014343982533186752934233860004490803671621425475216250735005823128453347406454921109053728444907609144869187813 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1248313473480883875930085523173367014343982533186752934233860004490803671621425475216250735005823128453347406454921109053728444907609144869187813 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G027082F04AtanDown) * q11EdgeS004G027082F04AtanP6) / (13 : Rat)) = N3.frac (1248313473480883875930085523173367014343982533186752934233860004490803671621425475216250735005823128453347406454921109053728444907609144869187813) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1082125446961757626725862283274126631331359933620375162776016484303601631399736803897426992109030588948196426152058006373991707154730369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1248313473480883875930085523173367014343982533186752934233860004490803671621425475216250735005823128453347406454921109053728444907609144869187813 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17006722107627492428713922754752065531558284382089888739141720471460867460664675836966066835115945666806570548175991203245521798766155238825851809564464763538317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanH0) - (((-q11EdgeS004G027082F04AtanDown) * q11EdgeS004G027082F04AtanP6) / (13 : Rat))) = N3.frac (-17006722107627492428713922754752065531558284382089888739141720471460867460664675836966066835115945666806570548175991203245521798766155238825851809564464763538317) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1082125446961757626725862283274126631331359933620375162776016484303601631399736803897426992109030588948196426152058006373991707154730369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1248313473480883875930085523173367014343982533186752934233860004490803671621425475216250735005823128453347406454921109053728444907609144869187813 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17006722107618841616342700229491870038882692948680484940186736273626626810833554567521730356572697049212980193895809505718789195480412900702642078190521291994227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanH0) + (((-q11EdgeS004G027082F04AtanDown) * q11EdgeS004G027082F04AtanP6) / (13 : Rat))) = N3.frac (-17006722107618841616342700229491870038882692948680484940186736273626626810833554567521730356572697049212980193895809505718789195480412900702642078190521291994227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-30357960933 : Int) * 1099511627776 - (-121431843733 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G027082F04AtanUp - q11EdgeS004G027082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17006722107618841616342700229491870038882692948680484940186736273626626810833554567521730356572697049212980193895809505718789195480412900702642078190521291994227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17006722107478222452893716359429285991666659772438039336850392648136176085587229697546594014214377860800485198054915101606425434152087446638168537378899451016307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanH0) + (((-q11EdgeS004G027082F04AtanDown) * q11EdgeS004G027082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G027082F04AtanUp - q11EdgeS004G027082F04AtanDown)) = N3.frac (-17006722107478222452893716359429285991666659772438039336850392648136176085587229697546594014214377860800485198054915101606425434152087446638168537378899451016307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G027082F04AtanSeries.lo = N3.frac (-17006722107627492428713922754752065531558284382089888739141720471460867460664675836966066835115945666806570548175991203245521798766155238825851809564464763538317) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_309c2e8b230609cc
  have hBridge53 : q11EdgeS004G027082F04AtanSeries.hi = N3.frac (-17006722107478222452893716359429285991666659772438039336850392648136176085587229697546594014214377860800485198054915101606425434152087446638168537378899451016307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87666b98554be162
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17006722107627492428713922754752065531558284382089888739141720471460867460664675836966066835115945666806570548175991203245521798766155238825851809564464763538317 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17006722107627492428713922754752065531558284382089888739141720471460867460664675836966066835115945666806570548175991203245521798766155238825851809564464763538317 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanH0) - (((-q11EdgeS004G027082F04AtanDown) * q11EdgeS004G027082F04AtanP6) / (13 : Rat))) = q11EdgeS004G027082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17006722107478222452893716359429285991666659772438039336850392648136176085587229697546594014214377860800485198054915101606425434152087446638168537378899451016307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17006722107478222452893716359429285991666659772438039336850392648136176085587229697546594014214377860800485198054915101606425434152087446638168537378899451016307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G027082F04AtanDown * q11EdgeS004G027082F04AtanH0) + (((-q11EdgeS004G027082F04AtanDown) * q11EdgeS004G027082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G027082F04AtanUp - q11EdgeS004G027082F04AtanDown)) = q11EdgeS004G027082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_31401b81244023ef : q11EdgeS004G027082F04AtanShifted.lo = N3.frac (1990320038382229167080465565313667810050945240989265472011716355438014897061076686053483461777110941969981920317868005151151812659871932364871929505446741478096269770063440899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e729b69bf645b52b : q11EdgeS004G027082F04AtanShifted.hi = N3.frac (1990320038396464661324986821371727774660375967149932010227661555062996449875905534504953418518226056456098906510063069893054037864406181426262370649914338365927709465838785533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanShifted_exact : atanS q11EdgeS004G027082F04AtanReduced = q11EdgeS004G027082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082F04AtanReduced q11EdgeS004G027082F04AtanRatio q11EdgeS004G027082F04AtanIndex q11EdgeS004G027082F04AtanSeries q11EdgeS004G027082F04AtanShifted
    q11EdgeS004G027082F04AtanIndex_exact q11EdgeS004G027082F04AtanRatio_exact q11EdgeS004G027082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082F04AtanSeries.lo = N3.frac (-17006722107627492428713922754752065531558284382089888739141720471460867460664675836966066835115945666806570548175991203245521798766155238825851809564464763538317) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_309c2e8b230609cc
  have hBridge9 : q11EdgeS004G027082F04AtanSeries.hi = N3.frac (-17006722107478222452893716359429285991666659772438039336850392648136176085587229697546594014214377860800485198054915101606425434152087446638168537378899451016307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87666b98554be162
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17006722107627492428713922754752065531558284382089888739141720471460867460664675836966066835115945666806570548175991203245521798766155238825851809564464763538317 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1990320038382229167080465565313667810050945240989265472011716355438014897061076686053483461777110941969981920317868005151151812659871932364871929505446741478096269770063440899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G027082F04AtanSeries.lo) = N3.frac (1990320038382229167080465565313667810050945240989265472011716355438014897061076686053483461777110941969981920317868005151151812659871932364871929505446741478096269770063440899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17006722107478222452893716359429285991666659772438039336850392648136176085587229697546594014214377860800485198054915101606425434152087446638168537378899451016307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1990320038396464661324986821371727774660375967149932010227661555062996449875905534504953418518226056456098906510063069893054037864406181426262370649914338365927709465838785533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G027082F04AtanSeries.hi) = N3.frac (1990320038396464661324986821371727774660375967149932010227661555062996449875905534504953418518226056456098906510063069893054037864406181426262370649914338365927709465838785533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082F04AtanShifted.lo = N3.frac (1990320038382229167080465565313667810050945240989265472011716355438014897061076686053483461777110941969981920317868005151151812659871932364871929505446741478096269770063440899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31401b81244023ef
  have hBridge21 : q11EdgeS004G027082F04AtanShifted.hi = N3.frac (1990320038396464661324986821371727774660375967149932010227661555062996449875905534504953418518226056456098906510063069893054037864406181426262370649914338365927709465838785533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e729b69bf645b52b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1990320038382229167080465565313667810050945240989265472011716355438014897061076686053483461777110941969981920317868005151151812659871932364871929505446741478096269770063440899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1990320038382229167080465565313667810050945240989265472011716355438014897061076686053483461777110941969981920317868005151151812659871932364871929505446741478096269770063440899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G027082F04AtanSeries.lo) = q11EdgeS004G027082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1990320038396464661324986821371727774660375967149932010227661555062996449875905534504953418518226056456098906510063069893054037864406181426262370649914338365927709465838785533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1990320038396464661324986821371727774660375967149932010227661555062996449875905534504953418518226056456098906510063069893054037864406181426262370649914338365927709465838785533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G027082F04AtanSeries.hi) = q11EdgeS004G027082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e5f663da6b65faaf : q11EdgeS004G027082F04AtanPositive.lo = N3.frac (21171052940064032268647981806493670682269056846781994547660120771609620704308796118103652529181661295030577919487790024517175177595325913980841401328700605777557210266307226627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d5ae45c428c0b06 : q11EdgeS004G027082F04AtanPositive.hi = N3.frac (21171052940078267762966228002518071502145859637889460687781865291716607183844762396393067659352300692179053356334395265638508248143123134741536938133722906430432241724714292221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F04AtanPositive_exact : atanP q11EdgeS004G027082F04AtanMagnitude = q11EdgeS004G027082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082F04AtanMagnitude q11EdgeS004G027082F04AtanReduced q11EdgeS004G027082F04AtanShifted q11EdgeS004G027082F04AtanPositive
    q11EdgeS004G027082F04AtanReduced_exact q11EdgeS004G027082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F04AtanMagnitude = N3.frac (39244348911754034015101) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (1 : Int) * 5329722035150000000000 < (39244348911754034015101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33914626876604034015100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082F04AtanShifted.lo = N3.frac (1990320038382229167080465565313667810050945240989265472011716355438014897061076686053483461777110941969981920317868005151151812659871932364871929505446741478096269770063440899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31401b81244023ef
  have hBridge24 : q11EdgeS004G027082F04AtanShifted.hi = N3.frac (1990320038396464661324986821371727774660375967149932010227661555062996449875905534504953418518226056456098906510063069893054037864406181426262370649914338365927709465838785533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e729b69bf645b52b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1990320038396464661324986821371727774660375967149932010227661555062996449875905534504953418518226056456098906510063069893054037864406181426262370649914338365927709465838785533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21171052940064032268647981806493670682269056846781994547660120771609620704308796118103652529181661295030577919487790024517175177595325913980841401328700605777557210266307226627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082F04AtanShifted.hi) = N3.frac (21171052940064032268647981806493670682269056846781994547660120771609620704308796118103652529181661295030577919487790024517175177595325913980841401328700605777557210266307226627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1990320038382229167080465565313667810050945240989265472011716355438014897061076686053483461777110941969981920317868005151151812659871932364871929505446741478096269770063440899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21171052940078267762966228002518071502145859637889460687781865291716607183844762396393067659352300692179053356334395265638508248143123134741536938133722906430432241724714292221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082F04AtanShifted.lo) = N3.frac (21171052940078267762966228002518071502145859637889460687781865291716607183844762396393067659352300692179053356334395265638508248143123134741536938133722906430432241724714292221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082F04AtanPositive.lo = N3.frac (21171052940064032268647981806493670682269056846781994547660120771609620704308796118103652529181661295030577919487790024517175177595325913980841401328700605777557210266307226627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5f663da6b65faaf
  have hBridge46 : q11EdgeS004G027082F04AtanPositive.hi = N3.frac (21171052940078267762966228002518071502145859637889460687781865291716607183844762396393067659352300692179053356334395265638508248143123134741536938133722906430432241724714292221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d5ae45c428c0b06
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21171052940064032268647981806493670682269056846781994547660120771609620704308796118103652529181661295030577919487790024517175177595325913980841401328700605777557210266307226627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21171052940064032268647981806493670682269056846781994547660120771609620704308796118103652529181661295030577919487790024517175177595325913980841401328700605777557210266307226627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082F04AtanShifted.hi) = q11EdgeS004G027082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21171052940078267762966228002518071502145859637889460687781865291716607183844762396393067659352300692179053356334395265638508248143123134741536938133722906430432241724714292221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21171052940078267762966228002518071502145859637889460687781865291716607183844762396393067659352300692179053356334395265638508248143123134741536938133722906430432241724714292221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082F04AtanShifted.lo) = q11EdgeS004G027082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082F04AtanValue_exact : atanI q11EdgeS004G027082F04AtanArgument = q11EdgeS004G027082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082F04AtanArgument q11EdgeS004G027082F04AtanMagnitude q11EdgeS004G027082F04AtanPositive q11EdgeS004G027082F04AtanValue
    q11EdgeS004G027082F04AtanMagnitude_exact q11EdgeS004G027082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F04AtanArgument = N3.frac (39244348911754034015101) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (0 : Int) * 5329722035150000000000 ≤ (39244348911754034015101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39244348911754034015101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082F04AtanPositive.lo = N3.frac (21171052940064032268647981806493670682269056846781994547660120771609620704308796118103652529181661295030577919487790024517175177595325913980841401328700605777557210266307226627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5f663da6b65faaf
  have hBridge10 : q11EdgeS004G027082F04AtanPositive.hi = N3.frac (21171052940078267762966228002518071502145859637889460687781865291716607183844762396393067659352300692179053356334395265638508248143123134741536938133722906430432241724714292221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d5ae45c428c0b06
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1578693647664 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21171052940064032268647981806493670682269056846781994547660120771609620704308796118103652529181661295030577919487790024517175177595325913980841401328700605777557210266307226627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7262248411913963931293771805056121339767765023441713211735540236759511070725780114357908329908080911849686021701819510466111400385426509577530162198430940872957197164899991552 rfl
  have hInt13 : (21171052940064032268647981806493670682269056846781994547660120771609620704308796118103652529181661295030577919487790024517175177595325913980841401328700605777557210266307226627 : Int) * 1099511627776 < ((1578693647664 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7482739581354207122180641184303799041392099072959272132491945730829523615179076418113781800973954364036483046950774829394907731725514243431188190327913251127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G027082F04AtanPositive.lo) = N3.frac (1578693647664) 1099511627776 := root129_rdn_cert (1578693647664 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1578693647666 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21171052940078267762966228002518071502145859637889460687781865291716607183844762396393067659352300692179053356334395265638508248143123134741536938133722906430432241724714292221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8169351948696667246128284093508613591718094399103747983148720053784472163860362186808870400461605959927134038059121087673858478035656390996999932495180122013317128443444330495 rfl
  have hInt17 : (21171052940078267762966228002518071502145859637889460687781865291716607183844762396393067659352300692179053356334395265638508248143123134741536938133722906430432241724714292221 : Int) * 1099511627776 ≤ (1578693647666 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6575636044571503807346128895851306789441769697297237361078765913804562522044494345662819730420429315959035030593473252187160654075284362011718420031164069986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G027082F04AtanPositive.hi) = N3.frac (1578693647666) 1099511627776 := root129_rup_cert (1578693647666 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082F04AtanValue.lo = N3.frac (98668352979) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G027082F04AtanValue.hi = N3.frac (789346823833) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1578693647664 : Int) * 68719476736 = (98668352979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082F04AtanPositive.lo) = q11EdgeS004G027082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1578693647666 : Int) * 549755813888 = (789346823833 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082F04AtanPositive.hi) = q11EdgeS004G027082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082F04 : EV := ⟨⟨((7578137451165 : Rat) / 1099511627776), ((1894534362821 : Rat) / 274877906944)⟩, ⟨((4119628547017 : Rat) / 2199023255552), ((4119628547053 : Rat) / 2199023255552)⟩, ⟨((98668352979 : Rat) / 68719476736), ((789346823833 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G027082F04AtU_exact : edge q11EdgeS004G027082F04U q11EdgeS004G027082Y = q11EdgeS004G027082F04 := by
  refine q11Edge082_exact q11EdgeS004G027082F04U q11EdgeS004G027082Y q11EdgeS004G027082F04LogArgument q11EdgeS004G027082F04AtanArgument q11EdgeS004G027082F04LogValue q11EdgeS004G027082F04AtanValue q11EdgeS004G027082F04
    q11EdgeS004G027082F04LogArgument_exact q11EdgeS004G027082F04AtanArgument_exact q11EdgeS004G027082F04LogValue_exact q11EdgeS004G027082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F04U = N3.frac (39244348911754034015101) (6083348409525503245000) := rfl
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
  have hInt18 : (0 : Int) * 6083348409525503245000 ≤ (39244348911754034015101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39244348911754034015101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082F04LogValue.lo = N3.frac (4119628547017) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G027082F04LogValue.hi = N3.frac (4119628547053) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4119628547017 : Int) * (2199023255552 : Int) = (4119628547017 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.lo) = N3.frac (4119628547017) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4119628547053 : Int) * (2199023255552 : Int) = (4119628547053 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.hi) = N3.frac (4119628547053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082F04AtanValue.lo = N3.frac (98668352979) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G027082F04AtanValue.hi = N3.frac (789346823833) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4119628547017 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1920605291465 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.lo) - (1 : Rat)) = N3.frac (1920605291465) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2675484924834370694678208053248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39244348911754034015101 : Int) * (1920605291465 : Int) * (2675484924834370694678208053248000 : Int) = (15074580836002702412792516063282593 : Int) * 6083348409525503245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.lo) - (1 : Rat))) = N3.frac (15074580836002702412792516063282593) (2675484924834370694678208053248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (653194561727141282880421888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (98668352979 : Int) * (653194561727141282880421888 : Int) = (821679523506460070643515625 : Int) * 1216669681905100649 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082F04AtanValue.lo) = N3.frac (821679523506460070643515625) (653194561727141282880421888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2675484924834370694678208053248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (653194561727141282880421888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (157381466166727687922247532544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15074580836002702412792516063282593 : Int) * 653194561727141282880421888 + (821679523506460070643515625 : Int) * 2675484924834370694678208053248000) * (157381466166727687922247532544000 : Int) = (1084716480252068403655785650781329 : Int) * 2675484924834370694678208053248000 * 653194561727141282880421888 := rfl
  have hBridge57 : ((q11EdgeS004G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F04AtanValue.lo)) = N3.frac (1084716480252068403655785650781329) (157381466166727687922247532544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4119628547053 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1920605291501 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.hi) - (1 : Rat)) = N3.frac (1920605291501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (786907330833638439611237662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (39244348911754034015101 : Int) * (1920605291501 : Int) * (786907330833638439611237662720000 : Int) = (4433700245966253448516807384762153 : Int) * 6083348409525503245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.hi) - (1 : Rat))) = N3.frac (4433700245966253448516807384762153) (786907330833638439611237662720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (789346823833 : Int) * (5225556493817130263043375104 : Int) = (6573436188060008255828046875 : Int) * 1216669681905100649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082F04AtanValue.hi) = N3.frac (6573436188060008255828046875) (5225556493817130263043375104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (786907330833638439611237662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4433700245966253448516807384762153 : Int) * 5225556493817130263043375104 + (6573436188060008255828046875 : Int) * 786907330833638439611237662720000) * (13377424624171853473391040266240000 : Int) = (92200900822859929759705525540956601 : Int) * 786907330833638439611237662720000 * 5225556493817130263043375104 := rfl
  have hBridge77 : ((q11EdgeS004G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F04AtanValue.hi)) = N3.frac (92200900822859929759705525540956601) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (157381466166727687922247532544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7578137451165 : Int) * 157381466166727687922247532544000 ≤ (1084716480252068403655785650781329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68645414736239119523986804834304 rfl
  have hInt80 : (1084716480252068403655785650781329 : Int) * 1099511627776 < ((7578137451165 : Int)+1) * 157381466166727687922247532544000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88736051430488568398260727709695 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F04AtanValue.lo))) = N3.frac (7578137451165) 1099511627776 := root129_rdn_cert (7578137451165 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13377424624171853473391040266240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7578137451284 : Int)-1) * 13377424624171853473391040266240000 < (92200900822859929759705525540956601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4125366309138179546715972096229375 rfl
  have hInt84 : (92200900822859929759705525540956601 : Int) * 1099511627776 ≤ (7578137451284 : Int) * 13377424624171853473391040266240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9252058315033673926675068170010624 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F04AtanValue.hi))) = N3.frac (7578137451284) 1099511627776 := root129_rup_cert (7578137451284 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082F04.g.lo = N3.frac (7578137451165) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7578137451165 : Int) * 1099511627776 = (7578137451165 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F04AtanValue.lo))) = q11EdgeS004G027082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082F04.g.hi = N3.frac (1894534362821) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7578137451284 : Int) * 274877906944 = (1894534362821 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F04AtanValue.hi))) = q11EdgeS004G027082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082F04.l.lo = N3.frac (4119628547017) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4119628547017 : Int) * 2199023255552 = (4119628547017 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.lo) = q11EdgeS004G027082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082F04.l.hi = N3.frac (4119628547053) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4119628547053 : Int) * 2199023255552 = (4119628547053 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F04LogValue.hi) = q11EdgeS004G027082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082F04.a.lo = N3.frac (98668352979) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (98668352979 : Int) * 68719476736 = (98668352979 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G027082F04AtanValue.lo = q11EdgeS004G027082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082F04.a.hi = N3.frac (789346823833) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (789346823833 : Int) * 549755813888 = (789346823833 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G027082F04AtanValue.hi = q11EdgeS004G027082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082F04_exact : edge (q11EdgeS004G027082X + frequencyEdge 4) q11EdgeS004G027082Y = q11EdgeS004G027082F04 := by
  rw [q11EdgeS004G027082F04U_exact]
  exact q11EdgeS004G027082F04AtU_exact

end Li2Lean.P0.Q11Data
end
