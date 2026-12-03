/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082F04U : Rat := ((34666976731880472889589 : Rat) / 5031030560458060805000)
def q11EdgeS002G022082F04LogArgument : Rat := ((1202612912539232696050594122816419203384588921 : Rat) / 25311268500262949416796221301077248025000000)
def q11EdgeS002G022082F04AtanArgument : Rat := ((34666976731880472889589 : Rat) / 902018187450000000000)
theorem q11EdgeS002G022082F04U_exact : q11EdgeS002G022082X + frequencyEdge 4 = q11EdgeS002G022082F04U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 2 + (9 : Int) * 5031030560458060805000) * (5031030560458060805000 : Int) = (34666976731880472889589 : Int) * 5031030560458060805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G022082X + frequencyEdge 4) = N3.frac (34666976731880472889589) (5031030560458060805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082F04U = N3.frac (34666976731880472889589) (5031030560458060805000) := rfl
  have hInt9 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34666976731880472889589 : Int) * 5031030560458060805000 = (34666976731880472889589 : Int) * 5031030560458060805000 := rfl
  have hBridge12 : (q11EdgeS002G022082X + frequencyEdge 4) = q11EdgeS002G022082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082F04LogArgument_exact : q11EdgeS002G022082F04U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082F04LogArgument := by
  have hBridge1 : q11EdgeS002G022082F04U = N3.frac (34666976731880472889589) (5031030560458060805000) := rfl
  have hInt2 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34666976731880472889589 : Int) * (34666976731880472889589 : Int) * (25311268500262949416796221301077248025000000 : Int) = (1201799275728742112713091622816419203384588921 : Int) * 5031030560458060805000 * 5031030560458060805000 := rfl
  have hBridge6 : (q11EdgeS002G022082F04U * q11EdgeS002G022082F04U) = N3.frac (1201799275728742112713091622816419203384588921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04U ^ 2) = (q11EdgeS002G022082F04U * q11EdgeS002G022082F04U) := pow_two q11EdgeS002G022082F04U
  have hBridge8 : (q11EdgeS002G022082F04U ^ 2) = N3.frac (1201799275728742112713091622816419203384588921) (25311268500262949416796221301077248025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1201799275728742112713091622816419203384588921 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 25311268500262949416796221301077248025000000) * (25311268500262949416796221301077248025000000 : Int) = (1202612912539232696050594122816419203384588921 : Int) * 25311268500262949416796221301077248025000000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082F04U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (1202612912539232696050594122816419203384588921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082F04LogArgument = N3.frac (1202612912539232696050594122816419203384588921) (25311268500262949416796221301077248025000000) := rfl
  have hInt23 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1202612912539232696050594122816419203384588921 : Int) * 25311268500262949416796221301077248025000000 = (1202612912539232696050594122816419203384588921 : Int) * 25311268500262949416796221301077248025000000 := rfl
  have hBridge26 : ((q11EdgeS002G022082F04U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082F04AtanArgument_exact : q11EdgeS002G022082F04U / q11EdgeS002G022082Y = q11EdgeS002G022082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G022082F04U = N3.frac (34666976731880472889589) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34666976731880472889589 : Int) * 1006206112091612161 * (902018187450000000000 : Int) = (34666976731880472889589 : Int) * 5031030560458060805000 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082F04U / q11EdgeS002G022082Y) = N3.frac (34666976731880472889589) (902018187450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082F04AtanArgument = N3.frac (34666976731880472889589) (902018187450000000000) := rfl
  have hInt10 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34666976731880472889589 : Int) * 902018187450000000000 = (34666976731880472889589 : Int) * 902018187450000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082F04U / q11EdgeS002G022082Y) = q11EdgeS002G022082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082F04LogK : Int := 6
def q11EdgeS002G022082F04LogDown : Rat := ((816266182637 : Rat) / 1099511627776)
def q11EdgeS002G022082F04LogUp : Rat := ((408133091319 : Rat) / 549755813888)
def q11EdgeS002G022082F04LogY : Rat := ((-283245445139 : Rat) / 1915777810413)
theorem q11EdgeS002G022082F04LogK_exact : logRed q11EdgeS002G022082F04LogArgument = q11EdgeS002G022082F04LogK := by
  have hBridge1 : q11EdgeS002G022082F04LogArgument = N3.frac (1202612912539232696050594122816419203384588921) (25311268500262949416796221301077248025000000) := rfl
  have hInt2 : (25311268500262949416796221301077248025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10227666581953807218186607230443999518649481 : Int) * 1202612912539232696050594122816419203384588921 + (-485946561567069133990078033291181416715283131 : Int) * 25311268500262949416796221301077248025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082F04LogArgument.num = (1202612912539232696050594122816419203384588921 : Int) ∧ q11EdgeS002G022082F04LogArgument.den = (25311268500262949416796221301077248025000000 : Nat) := N3.canonical hInt2 (10227666581953807218186607230443999518649481) (-485946561567069133990078033291181416715283131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1202612912539232696050594122816419203384588921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1202612912539232696050594122816419203384588921 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1202612912539232696050594122816419203384588921 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25311268500262949416796221301077248025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25311268500262949416796221301077248025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25311268500262949416796221301077248025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (809960592008414381337479081634471936800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1202612912539232696050594122816419203384588921 : Int) * 1 * (809960592008414381337479081634471936800000000 : Int) = (1202612912539232696050594122816419203384588921 : Int) * 25311268500262949416796221301077248025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082F04LogArgument / pow2z (5 : Int)) = N3.frac (1202612912539232696050594122816419203384588921) (809960592008414381337479081634471936800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (809960592008414381337479081634471936800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809960592008414381337479081634471936799999999 rfl
  have hInt41 : (4 : Int) * 809960592008414381337479081634471936800000000 < (1202612912539232696050594122816419203384588921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367996369584040562801866041911369862953766762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G022082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G022082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1202612912539232696050594122816419203384588921 : Int) - (Nat.log2 25311268500262949416796221301077248025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G022082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G022082F04LogDown_exact : rdn (q11EdgeS002G022082F04LogArgument / pow2z q11EdgeS002G022082F04LogK) = q11EdgeS002G022082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G022082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G022082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F04LogArgument = N3.frac (1202612912539232696050594122816419203384588921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1619921184016828762674958163268943873600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1202612912539232696050594122816419203384588921 : Int) * 1 * (1619921184016828762674958163268943873600000000 : Int) = (1202612912539232696050594122816419203384588921 : Int) * 25311268500262949416796221301077248025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F04LogArgument / pow2z q11EdgeS002G022082F04LogK) = N3.frac (1202612912539232696050594122816419203384588921) (1619921184016828762674958163268943873600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1619921184016828762674958163268943873600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816266182637 : Int) * 1619921184016828762674958163268943873600000000 ≤ (1202612912539232696050594122816419203384588921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222031021437661664558135054894730398125469696 rfl
  have hInt18 : (1202612912539232696050594122816419203384588921 : Int) * 1099511627776 < ((816266182637 : Int)+1) * 1619921184016828762674958163268943873600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1397890162579167098116823108374213475474530303 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082F04LogArgument / pow2z q11EdgeS002G022082F04LogK)) = N3.frac (816266182637) 1099511627776 := root129_rdn_cert (816266182637 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082F04LogDown = N3.frac (816266182637) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816266182637 : Int) * 1099511627776 = (816266182637 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082F04LogArgument / pow2z q11EdgeS002G022082F04LogK)) = q11EdgeS002G022082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082F04LogUp_exact : rup (q11EdgeS002G022082F04LogArgument / pow2z q11EdgeS002G022082F04LogK) = q11EdgeS002G022082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G022082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G022082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F04LogArgument = N3.frac (1202612912539232696050594122816419203384588921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1619921184016828762674958163268943873600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1202612912539232696050594122816419203384588921 : Int) * 1 * (1619921184016828762674958163268943873600000000 : Int) = (1202612912539232696050594122816419203384588921 : Int) * 25311268500262949416796221301077248025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F04LogArgument / pow2z q11EdgeS002G022082F04LogK) = N3.frac (1202612912539232696050594122816419203384588921) (1619921184016828762674958163268943873600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1619921184016828762674958163268943873600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816266182638 : Int)-1) * 1619921184016828762674958163268943873600000000 < (1202612912539232696050594122816419203384588921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222031021437661664558135054894730398125469695 rfl
  have hInt18 : (1202612912539232696050594122816419203384588921 : Int) * 1099511627776 ≤ (816266182638 : Int) * 1619921184016828762674958163268943873600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1397890162579167098116823108374213475474530304 rfl
  have hBridge19 : (rup (q11EdgeS002G022082F04LogArgument / pow2z q11EdgeS002G022082F04LogK)) = N3.frac (816266182638) 1099511627776 := root129_rup_cert (816266182638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082F04LogUp = N3.frac (408133091319) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816266182638 : Int) * 549755813888 = (408133091319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082F04LogArgument / pow2z q11EdgeS002G022082F04LogK)) = q11EdgeS002G022082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082F04LogY_exact : logCoordinate q11EdgeS002G022082F04LogDown = q11EdgeS002G022082F04LogY := by
  have hBridge1 : q11EdgeS002G022082F04LogDown = N3.frac (816266182637) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816266182637 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283245445139 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082F04LogDown - (1 : Rat)) = N3.frac (-283245445139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816266182637 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915777810413 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082F04LogDown + (1 : Rat)) = N3.frac (1915777810413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283245445139 : Int) * 1099511627776 * (1915777810413 : Int) = (-283245445139 : Int) * 1099511627776 * (1915777810413 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082F04LogDown - (1 : Rat)) / (q11EdgeS002G022082F04LogDown + (1 : Rat))) = N3.frac (-283245445139) (1915777810413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082F04LogDown = ((q11EdgeS002G022082F04LogDown - (1 : Rat)) / (q11EdgeS002G022082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082F04LogDown = N3.frac (-283245445139) (1915777810413) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt23 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283245445139 : Int) * 1915777810413 = (-283245445139 : Int) * 1915777810413 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082F04LogDown = q11EdgeS002G022082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082F04LogH0 : Rat := ((258289619436513849963690764370150943495463425577610330375044975312219493356157406603634036943682328949069891522607664868535148 : Rat) / 256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865)
def q11EdgeS002G022082F04LogH1 : Rat := ((23596569268024312697506393841832452742995018194805732569090621176610214312048716753152182280502290923 : Rat) / 69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585)
def q11EdgeS002G022082F04LogH2 : Rat := ((3867280423939561454331136326604915983257146860692307538979741303952002031968 : Rat) / 19034065602210454990928364254111014124096187091899511484326339047131839353465)
def q11EdgeS002G022082F04LogH3 : Rat := ((150738687040062053458518191399689386835657864287655 : Rat) / 1037220949717318828923375912967720380370275924909597)
def q11EdgeS002G022082F04LogH4 : Rat := ((4566033627478558512455572 : Rat) / 40372250807579114283536259)
def q11EdgeS002G022082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082F04LogP1 : Rat := ((80227982191990258729321 : Rat) / 3670204618870828571230569)
def q11EdgeS002G022082F04LogP2 : Rat := ((6436529126598306079882875567395618441545121041 : Rat) / 13470401944380764011991894973606758186626960063761)
def q11EdgeS002G022082F04LogP3 : Rat := ((516389744146955513741753208908740541659589887415514806708947800743161 : Rat) / 49439131434312870106307439621067569153496589849089640219029452070472310009)
def q11EdgeS002G022082F04LogP4 : Rat := ((41428907197548352895215992681576162007302014737769919676188340619603600848090591111340923681 : Rat) / 181451728543177067710826703962260772276621787697753763971648818734813427645263216316643197185465121)
def q11EdgeS002G022082F04LogP5 : Rat := ((3323757628878526311937373813020351739704652095897059580674445933675198096282728631633868789911770405387773497950601 : Rat) / 665964972201264235818546798753069637295016847204592924846976214751742772449908623985680471351005663016930696622627598483849)
def q11EdgeS002G022082F04LogP6 : Rat := ((266658367860158176262580766338228711559392010108352520735930777793665065965424773069965717577792656536736412308063381662096712543888271921 : Rat) / 2444227716979262948971104007379378242118962591948901683257074787542324523846069542581496707231907114201847916467196147311740409857116614004601580081)
theorem q11EdgeS002G022082F04LogH6_exact : hsum (q11EdgeS002G022082F04LogY ^ 2) 6 0 = q11EdgeS002G022082F04LogH6 := by
  have hBridge1 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt2 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge6 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge8 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082F04LogH5_exact : hsum (q11EdgeS002G022082F04LogY ^ 2) 5 1 = q11EdgeS002G022082F04LogH5 := by
  have hBridge1 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt2 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge6 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge8 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80227982191990258729321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3670204618870828571230569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH6)) = q11EdgeS002G022082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F04LogY ^ 2) 5 0 q11EdgeS002G022082F04LogH6 q11EdgeS002G022082F04LogH5 q11EdgeS002G022082F04LogH6_exact hBridge32
theorem q11EdgeS002G022082F04LogH4_exact : hsum (q11EdgeS002G022082F04LogY ^ 2) 4 2 = q11EdgeS002G022082F04LogH4 := by
  have hBridge1 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt2 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge6 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge8 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F04LogH4 = N3.frac (4566033627478558512455572) (40372250807579114283536259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40372250807579114283536259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80227982191990258729321 : Int) * (1 : Int) * (40372250807579114283536259 : Int) = (80227982191990258729321 : Int) * 3670204618870828571230569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH5) = N3.frac (80227982191990258729321) (40372250807579114283536259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40372250807579114283536259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40372250807579114283536259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40372250807579114283536259 + (80227982191990258729321 : Int) * 9) * (40372250807579114283536259 : Int) = (4566033627478558512455572 : Int) * 9 * 40372250807579114283536259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH5)) = N3.frac (4566033627478558512455572) (40372250807579114283536259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40372250807579114283536259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40372250807579114283536259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4566033627478558512455572 : Int) * 40372250807579114283536259 = (4566033627478558512455572 : Int) * 40372250807579114283536259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH5)) = q11EdgeS002G022082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F04LogY ^ 2) 4 1 q11EdgeS002G022082F04LogH5 q11EdgeS002G022082F04LogH4 q11EdgeS002G022082F04LogH5_exact hBridge32
theorem q11EdgeS002G022082F04LogH3_exact : hsum (q11EdgeS002G022082F04LogY ^ 2) 3 3 = q11EdgeS002G022082F04LogH3 := by
  have hBridge1 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt2 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge6 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge8 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F04LogH3 = N3.frac (150738687040062053458518191399689386835657864287655) (1037220949717318828923375912967720380370275924909597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F04LogH4 = N3.frac (4566033627478558512455572) (40372250807579114283536259) := rfl
  have hInt19 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40372250807579114283536259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148174421388188404131910844709674340052896560701371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80227982191990258729321 : Int) * (4566033627478558512455572 : Int) * (148174421388188404131910844709674340052896560701371 : Int) = (366323664553378475229620955716435254680186226612 : Int) * 3670204618870828571230569 * 40372250807579114283536259 := rfl
  have hBridge23 : ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH4) = N3.frac (366323664553378475229620955716435254680186226612) (148174421388188404131910844709674340052896560701371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148174421388188404131910844709674340052896560701371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1037220949717318828923375912967720380370275924909597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148174421388188404131910844709674340052896560701371 + (366323664553378475229620955716435254680186226612 : Int) * 7) * (1037220949717318828923375912967720380370275924909597 : Int) = (150738687040062053458518191399689386835657864287655 : Int) * 7 * 148174421388188404131910844709674340052896560701371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH4)) = N3.frac (150738687040062053458518191399689386835657864287655) (1037220949717318828923375912967720380370275924909597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1037220949717318828923375912967720380370275924909597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1037220949717318828923375912967720380370275924909597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150738687040062053458518191399689386835657864287655 : Int) * 1037220949717318828923375912967720380370275924909597 = (150738687040062053458518191399689386835657864287655 : Int) * 1037220949717318828923375912967720380370275924909597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH4)) = q11EdgeS002G022082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F04LogY ^ 2) 3 2 q11EdgeS002G022082F04LogH4 q11EdgeS002G022082F04LogH3 q11EdgeS002G022082F04LogH4_exact hBridge32
theorem q11EdgeS002G022082F04LogH2_exact : hsum (q11EdgeS002G022082F04LogY ^ 2) 2 4 = q11EdgeS002G022082F04LogH2 := by
  have hBridge1 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt2 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge6 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge8 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F04LogH2 = N3.frac (3867280423939561454331136326604915983257146860692307538979741303952002031968) (19034065602210454990928364254111014124096187091899511484326339047131839353465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F04LogH3 = N3.frac (150738687040062053458518191399689386835657864287655) (1037220949717318828923375912967720380370275924909597) := rfl
  have hInt19 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1037220949717318828923375912967720380370275924909597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3806813120442090998185672850822202824819237418379902296865267809426367870693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80227982191990258729321 : Int) * (150738687040062053458518191399689386835657864287655 : Int) * (3806813120442090998185672850822202824819237418379902296865267809426367870693 : Int) = (12093460699494091229092695156542631687581888462481048422894698905126832255 : Int) * 3670204618870828571230569 * 1037220949717318828923375912967720380370275924909597 := rfl
  have hBridge23 : ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH3) = N3.frac (12093460699494091229092695156542631687581888462481048422894698905126832255) (3806813120442090998185672850822202824819237418379902296865267809426367870693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3806813120442090998185672850822202824819237418379902296865267809426367870693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19034065602210454990928364254111014124096187091899511484326339047131839353465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3806813120442090998185672850822202824819237418379902296865267809426367870693 + (12093460699494091229092695156542631687581888462481048422894698905126832255 : Int) * 5) * (19034065602210454990928364254111014124096187091899511484326339047131839353465 : Int) = (3867280423939561454331136326604915983257146860692307538979741303952002031968 : Int) * 5 * 3806813120442090998185672850822202824819237418379902296865267809426367870693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH3)) = N3.frac (3867280423939561454331136326604915983257146860692307538979741303952002031968) (19034065602210454990928364254111014124096187091899511484326339047131839353465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19034065602210454990928364254111014124096187091899511484326339047131839353465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19034065602210454990928364254111014124096187091899511484326339047131839353465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3867280423939561454331136326604915983257146860692307538979741303952002031968 : Int) * 19034065602210454990928364254111014124096187091899511484326339047131839353465 = (3867280423939561454331136326604915983257146860692307538979741303952002031968 : Int) * 19034065602210454990928364254111014124096187091899511484326339047131839353465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH3)) = q11EdgeS002G022082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F04LogY ^ 2) 2 3 q11EdgeS002G022082F04LogH3 q11EdgeS002G022082F04LogH2 q11EdgeS002G022082F04LogH3_exact hBridge32
theorem q11EdgeS002G022082F04LogH1_exact : hsum (q11EdgeS002G022082F04LogY ^ 2) 1 5 = q11EdgeS002G022082F04LogH1 := by
  have hBridge1 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt2 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge6 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge8 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F04LogH1 = N3.frac (23596569268024312697506393841832452742995018194805732569090621176610214312048716753152182280502290923) (69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F04LogH2 = N3.frac (3867280423939561454331136326604915983257146860692307538979741303952002031968) (19034065602210454990928364254111014124096187091899511484326339047131839353465) := rfl
  have hInt19 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19034065602210454990928364254111014124096187091899511484326339047131839353465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80227982191990258729321 : Int) * (3867280423939561454331136326604915983257146860692307538979741303952002031968 : Int) * (69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 : Int) = (310264104983255674616966833342320300828555440260666192729022772309157764239937325849638641700933728 : Int) * 3670204618870828571230569 * 19034065602210454990928364254111014124096187091899511484326339047131839353465 := rfl
  have hBridge23 : ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH2) = N3.frac (310264104983255674616966833342320300828555440260666192729022772309157764239937325849638641700933728) (69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 + (310264104983255674616966833342320300828555440260666192729022772309157764239937325849638641700933728 : Int) * 3) * (69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 : Int) = (23596569268024312697506393841832452742995018194805732569090621176610214312048716753152182280502290923 : Int) * 3 * 69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH2)) = N3.frac (23596569268024312697506393841832452742995018194805732569090621176610214312048716753152182280502290923) (69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23596569268024312697506393841832452742995018194805732569090621176610214312048716753152182280502290923 : Int) * 69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 = (23596569268024312697506393841832452742995018194805732569090621176610214312048716753152182280502290923 : Int) * 69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH2)) = q11EdgeS002G022082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F04LogY ^ 2) 1 4 q11EdgeS002G022082F04LogH2 q11EdgeS002G022082F04LogH1 q11EdgeS002G022082F04LogH2_exact hBridge32
theorem q11EdgeS002G022082F04LogH0_exact : hsum (q11EdgeS002G022082F04LogY ^ 2) 0 6 = q11EdgeS002G022082F04LogH0 := by
  have hBridge1 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt2 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge6 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge8 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082F04LogH0 = N3.frac (258289619436513849963690764370150943495463425577610330375044975312219493356157406603634036943682328949069891522607664868535148) (256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082F04LogH1 = N3.frac (23596569268024312697506393841832452742995018194805732569090621176610214312048716753152182280502290923) (69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585) := rfl
  have hInt19 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80227982191990258729321 : Int) * (23596569268024312697506393841832452742995018194805732569090621176610214312048716753152182280502290923 : Int) * (256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 : Int) = (1893105139027119173550246850219133136881939403842054308959132632798525962942586369147055473545148687551573322896039452253283 : Int) * 3670204618870828571230569 * 69858915489123171068668281025470397326499388263635199129084795212903169643426338281907630916404071585 := rfl
  have hBridge23 : ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH1) = N3.frac (1893105139027119173550246850219133136881939403842054308959132632798525962942586369147055473545148687551573322896039452253283) (256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 + (1893105139027119173550246850219133136881939403842054308959132632798525962942586369147055473545148687551573322896039452253283 : Int) * 1) * (256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 : Int) = (258289619436513849963690764370150943495463425577610330375044975312219493356157406603634036943682328949069891522607664868535148 : Int) * 1 * 256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH1)) = N3.frac (258289619436513849963690764370150943495463425577610330375044975312219493356157406603634036943682328949069891522607664868535148) (256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (258289619436513849963690764370150943495463425577610330375044975312219493356157406603634036943682328949069891522607664868535148 : Int) * 256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 = (258289619436513849963690764370150943495463425577610330375044975312219493356157406603634036943682328949069891522607664868535148 : Int) * 256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082F04LogY ^ 2) * q11EdgeS002G022082F04LogH1)) = q11EdgeS002G022082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082F04LogY ^ 2) 0 5 q11EdgeS002G022082F04LogH1 q11EdgeS002G022082F04LogH0 q11EdgeS002G022082F04LogH1_exact hBridge32
theorem q11EdgeS002G022082F04LogP0_exact : (q11EdgeS002G022082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082F04LogP0 := by
  have hBridge1 : q11EdgeS002G022082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082F04LogP1_exact : (q11EdgeS002G022082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082F04LogP1 := by
  have hBridge1 : q11EdgeS002G022082F04LogP1 = N3.frac (80227982191990258729321) (3670204618870828571230569) := rfl
  have hBridge2 : q11EdgeS002G022082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt4 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge8 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge10 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80227982191990258729321 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1 * 3670204618870828571230569 := rfl
  have hBridge15 : (q11EdgeS002G022082F04LogP0 * (q11EdgeS002G022082F04LogY ^ 2)) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80227982191990258729321 : Int) * 3670204618870828571230569 = (80227982191990258729321 : Int) * 3670204618870828571230569 := rfl
  have hBridge19 : (q11EdgeS002G022082F04LogP0 * (q11EdgeS002G022082F04LogY ^ 2)) = q11EdgeS002G022082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F04LogY ^ 2) 0 q11EdgeS002G022082F04LogP0 q11EdgeS002G022082F04LogP1 q11EdgeS002G022082F04LogP0_exact hBridge19
theorem q11EdgeS002G022082F04LogP2_exact : (q11EdgeS002G022082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082F04LogP2 := by
  have hBridge1 : q11EdgeS002G022082F04LogP2 = N3.frac (6436529126598306079882875567395618441545121041) (13470401944380764011991894973606758186626960063761) := rfl
  have hBridge2 : q11EdgeS002G022082F04LogP1 = N3.frac (80227982191990258729321) (3670204618870828571230569) := rfl
  have hBridge3 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt4 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge8 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge10 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge9.trans hBridge8
  have hInt11 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13470401944380764011991894973606758186626960063761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80227982191990258729321 : Int) * (80227982191990258729321 : Int) * (13470401944380764011991894973606758186626960063761 : Int) = (6436529126598306079882875567395618441545121041 : Int) * 3670204618870828571230569 * 3670204618870828571230569 := rfl
  have hBridge15 : (q11EdgeS002G022082F04LogP1 * (q11EdgeS002G022082F04LogY ^ 2)) = N3.frac (6436529126598306079882875567395618441545121041) (13470401944380764011991894973606758186626960063761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13470401944380764011991894973606758186626960063761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13470401944380764011991894973606758186626960063761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6436529126598306079882875567395618441545121041 : Int) * 13470401944380764011991894973606758186626960063761 = (6436529126598306079882875567395618441545121041 : Int) * 13470401944380764011991894973606758186626960063761 := rfl
  have hBridge19 : (q11EdgeS002G022082F04LogP1 * (q11EdgeS002G022082F04LogY ^ 2)) = q11EdgeS002G022082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F04LogY ^ 2) 1 q11EdgeS002G022082F04LogP1 q11EdgeS002G022082F04LogP2 q11EdgeS002G022082F04LogP1_exact hBridge19
theorem q11EdgeS002G022082F04LogP3_exact : (q11EdgeS002G022082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082F04LogP3 := by
  have hBridge1 : q11EdgeS002G022082F04LogP3 = N3.frac (516389744146955513741753208908740541659589887415514806708947800743161) (49439131434312870106307439621067569153496589849089640219029452070472310009) := rfl
  have hBridge2 : q11EdgeS002G022082F04LogP2 = N3.frac (6436529126598306079882875567395618441545121041) (13470401944380764011991894973606758186626960063761) := rfl
  have hBridge3 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt4 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge8 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge10 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge9.trans hBridge8
  have hInt11 : (13470401944380764011991894973606758186626960063761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49439131434312870106307439621067569153496589849089640219029452070472310009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6436529126598306079882875567395618441545121041 : Int) * (80227982191990258729321 : Int) * (49439131434312870106307439621067569153496589849089640219029452070472310009 : Int) = (516389744146955513741753208908740541659589887415514806708947800743161 : Int) * 13470401944380764011991894973606758186626960063761 * 3670204618870828571230569 := rfl
  have hBridge15 : (q11EdgeS002G022082F04LogP2 * (q11EdgeS002G022082F04LogY ^ 2)) = N3.frac (516389744146955513741753208908740541659589887415514806708947800743161) (49439131434312870106307439621067569153496589849089640219029452070472310009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49439131434312870106307439621067569153496589849089640219029452070472310009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49439131434312870106307439621067569153496589849089640219029452070472310009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (516389744146955513741753208908740541659589887415514806708947800743161 : Int) * 49439131434312870106307439621067569153496589849089640219029452070472310009 = (516389744146955513741753208908740541659589887415514806708947800743161 : Int) * 49439131434312870106307439621067569153496589849089640219029452070472310009 := rfl
  have hBridge19 : (q11EdgeS002G022082F04LogP2 * (q11EdgeS002G022082F04LogY ^ 2)) = q11EdgeS002G022082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F04LogY ^ 2) 2 q11EdgeS002G022082F04LogP2 q11EdgeS002G022082F04LogP3 q11EdgeS002G022082F04LogP2_exact hBridge19
theorem q11EdgeS002G022082F04LogP4_exact : (q11EdgeS002G022082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082F04LogP4 := by
  have hBridge1 : q11EdgeS002G022082F04LogP4 = N3.frac (41428907197548352895215992681576162007302014737769919676188340619603600848090591111340923681) (181451728543177067710826703962260772276621787697753763971648818734813427645263216316643197185465121) := rfl
  have hBridge2 : q11EdgeS002G022082F04LogP3 = N3.frac (516389744146955513741753208908740541659589887415514806708947800743161) (49439131434312870106307439621067569153496589849089640219029452070472310009) := rfl
  have hBridge3 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt4 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge8 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge10 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge9.trans hBridge8
  have hInt11 : (49439131434312870106307439621067569153496589849089640219029452070472310009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181451728543177067710826703962260772276621787697753763971648818734813427645263216316643197185465121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (516389744146955513741753208908740541659589887415514806708947800743161 : Int) * (80227982191990258729321 : Int) * (181451728543177067710826703962260772276621787697753763971648818734813427645263216316643197185465121 : Int) = (41428907197548352895215992681576162007302014737769919676188340619603600848090591111340923681 : Int) * 49439131434312870106307439621067569153496589849089640219029452070472310009 * 3670204618870828571230569 := rfl
  have hBridge15 : (q11EdgeS002G022082F04LogP3 * (q11EdgeS002G022082F04LogY ^ 2)) = N3.frac (41428907197548352895215992681576162007302014737769919676188340619603600848090591111340923681) (181451728543177067710826703962260772276621787697753763971648818734813427645263216316643197185465121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181451728543177067710826703962260772276621787697753763971648818734813427645263216316643197185465121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181451728543177067710826703962260772276621787697753763971648818734813427645263216316643197185465121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41428907197548352895215992681576162007302014737769919676188340619603600848090591111340923681 : Int) * 181451728543177067710826703962260772276621787697753763971648818734813427645263216316643197185465121 = (41428907197548352895215992681576162007302014737769919676188340619603600848090591111340923681 : Int) * 181451728543177067710826703962260772276621787697753763971648818734813427645263216316643197185465121 := rfl
  have hBridge19 : (q11EdgeS002G022082F04LogP3 * (q11EdgeS002G022082F04LogY ^ 2)) = q11EdgeS002G022082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F04LogY ^ 2) 3 q11EdgeS002G022082F04LogP3 q11EdgeS002G022082F04LogP4 q11EdgeS002G022082F04LogP3_exact hBridge19
theorem q11EdgeS002G022082F04LogP5_exact : (q11EdgeS002G022082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082F04LogP5 := by
  have hBridge1 : q11EdgeS002G022082F04LogP5 = N3.frac (3323757628878526311937373813020351739704652095897059580674445933675198096282728631633868789911770405387773497950601) (665964972201264235818546798753069637295016847204592924846976214751742772449908623985680471351005663016930696622627598483849) := rfl
  have hBridge2 : q11EdgeS002G022082F04LogP4 = N3.frac (41428907197548352895215992681576162007302014737769919676188340619603600848090591111340923681) (181451728543177067710826703962260772276621787697753763971648818734813427645263216316643197185465121) := rfl
  have hBridge3 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt4 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge8 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge10 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge9.trans hBridge8
  have hInt11 : (181451728543177067710826703962260772276621787697753763971648818734813427645263216316643197185465121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (665964972201264235818546798753069637295016847204592924846976214751742772449908623985680471351005663016930696622627598483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41428907197548352895215992681576162007302014737769919676188340619603600848090591111340923681 : Int) * (80227982191990258729321 : Int) * (665964972201264235818546798753069637295016847204592924846976214751742772449908623985680471351005663016930696622627598483849 : Int) = (3323757628878526311937373813020351739704652095897059580674445933675198096282728631633868789911770405387773497950601 : Int) * 181451728543177067710826703962260772276621787697753763971648818734813427645263216316643197185465121 * 3670204618870828571230569 := rfl
  have hBridge15 : (q11EdgeS002G022082F04LogP4 * (q11EdgeS002G022082F04LogY ^ 2)) = N3.frac (3323757628878526311937373813020351739704652095897059580674445933675198096282728631633868789911770405387773497950601) (665964972201264235818546798753069637295016847204592924846976214751742772449908623985680471351005663016930696622627598483849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (665964972201264235818546798753069637295016847204592924846976214751742772449908623985680471351005663016930696622627598483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (665964972201264235818546798753069637295016847204592924846976214751742772449908623985680471351005663016930696622627598483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3323757628878526311937373813020351739704652095897059580674445933675198096282728631633868789911770405387773497950601 : Int) * 665964972201264235818546798753069637295016847204592924846976214751742772449908623985680471351005663016930696622627598483849 = (3323757628878526311937373813020351739704652095897059580674445933675198096282728631633868789911770405387773497950601 : Int) * 665964972201264235818546798753069637295016847204592924846976214751742772449908623985680471351005663016930696622627598483849 := rfl
  have hBridge19 : (q11EdgeS002G022082F04LogP4 * (q11EdgeS002G022082F04LogY ^ 2)) = q11EdgeS002G022082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F04LogY ^ 2) 4 q11EdgeS002G022082F04LogP4 q11EdgeS002G022082F04LogP5 q11EdgeS002G022082F04LogP4_exact hBridge19
theorem q11EdgeS002G022082F04LogP6_exact : (q11EdgeS002G022082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082F04LogP6 := by
  have hBridge1 : q11EdgeS002G022082F04LogP6 = N3.frac (266658367860158176262580766338228711559392010108352520735930777793665065965424773069965717577792656536736412308063381662096712543888271921) (2444227716979262948971104007379378242118962591948901683257074787542324523846069542581496707231907114201847916467196147311740409857116614004601580081) := rfl
  have hBridge2 : q11EdgeS002G022082F04LogP5 = N3.frac (3323757628878526311937373813020351739704652095897059580674445933675198096282728631633868789911770405387773497950601) (665964972201264235818546798753069637295016847204592924846976214751742772449908623985680471351005663016930696622627598483849) := rfl
  have hBridge3 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hInt4 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge8 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge10 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge9.trans hBridge8
  have hInt11 : (665964972201264235818546798753069637295016847204592924846976214751742772449908623985680471351005663016930696622627598483849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2444227716979262948971104007379378242118962591948901683257074787542324523846069542581496707231907114201847916467196147311740409857116614004601580081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3323757628878526311937373813020351739704652095897059580674445933675198096282728631633868789911770405387773497950601 : Int) * (80227982191990258729321 : Int) * (2444227716979262948971104007379378242118962591948901683257074787542324523846069542581496707231907114201847916467196147311740409857116614004601580081 : Int) = (266658367860158176262580766338228711559392010108352520735930777793665065965424773069965717577792656536736412308063381662096712543888271921 : Int) * 665964972201264235818546798753069637295016847204592924846976214751742772449908623985680471351005663016930696622627598483849 * 3670204618870828571230569 := rfl
  have hBridge15 : (q11EdgeS002G022082F04LogP5 * (q11EdgeS002G022082F04LogY ^ 2)) = N3.frac (266658367860158176262580766338228711559392010108352520735930777793665065965424773069965717577792656536736412308063381662096712543888271921) (2444227716979262948971104007379378242118962591948901683257074787542324523846069542581496707231907114201847916467196147311740409857116614004601580081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2444227716979262948971104007379378242118962591948901683257074787542324523846069542581496707231907114201847916467196147311740409857116614004601580081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2444227716979262948971104007379378242118962591948901683257074787542324523846069542581496707231907114201847916467196147311740409857116614004601580081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (266658367860158176262580766338228711559392010108352520735930777793665065965424773069965717577792656536736412308063381662096712543888271921 : Int) * 2444227716979262948971104007379378242118962591948901683257074787542324523846069542581496707231907114201847916467196147311740409857116614004601580081 = (266658367860158176262580766338228711559392010108352520735930777793665065965424773069965717577792656536736412308063381662096712543888271921 : Int) * 2444227716979262948971104007379378242118962591948901683257074787542324523846069542581496707231907114201847916467196147311740409857116614004601580081 := rfl
  have hBridge19 : (q11EdgeS002G022082F04LogP5 * (q11EdgeS002G022082F04LogY ^ 2)) = q11EdgeS002G022082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F04LogY ^ 2) 5 q11EdgeS002G022082F04LogP5 q11EdgeS002G022082F04LogP6 q11EdgeS002G022082F04LogP5_exact hBridge19
def q11EdgeS002G022082F04LogPositive : QI := ⟨((4245216818013 : Rat) / 1099511627776), ((530652102261 : Rat) / 137438953472)⟩
theorem q11EdgeS002G022082F04LogPositive_exact : logPos q11EdgeS002G022082F04LogArgument q11EdgeS002G022082F04LogK = q11EdgeS002G022082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082F04LogArgument q11EdgeS002G022082F04LogK q11EdgeS002G022082F04LogDown q11EdgeS002G022082F04LogUp q11EdgeS002G022082F04LogY q11EdgeS002G022082F04LogH0 q11EdgeS002G022082F04LogP6 q11EdgeS002G022082F04LogPositive
    q11EdgeS002G022082F04LogDown_exact q11EdgeS002G022082F04LogUp_exact q11EdgeS002G022082F04LogY_exact q11EdgeS002G022082F04LogH0_exact q11EdgeS002G022082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F04LogDown = N3.frac (816266182637) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082F04LogUp = N3.frac (408133091319) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G022082F04LogY = N3.frac (-283245445139) (1915777810413) := rfl
  have hBridge7 : q11EdgeS002G022082F04LogH0 = N3.frac (258289619436513849963690764370150943495463425577610330375044975312219493356157406603634036943682328949069891522607664868535148) (256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865) := rfl
  have hBridge8 : q11EdgeS002G022082F04LogP6 = N3.frac (266658367860158176262580766338228711559392010108352520735930777793665065965424773069965717577792656536736412308063381662096712543888271921) (2444227716979262948971104007379378242118962591948901683257074787542324523846069542581496707231907114201847916467196147311740409857116614004601580081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816266182637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816266182636 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915777810413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915777810412 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283245445139 : Int) * 1 < (0 : Int) * 1915777810413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283245445138 rfl
  have hBridge16 : q11EdgeS002G022082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G022082F04LogY) = N3.frac (283245445139) (1915777810413) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283245445139) (1915777810413))
  have hInt18 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283245445139 : Int) * (258289619436513849963690764370150943495463425577610330375044975312219493356157406603634036943682328949069891522607664868535148 : Int) * (491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245 : Int) = (-73159358232078271783304249541366564954993374604824036218964466849454875901737857699998140929164872336987527484343450517741569910127245572 : Int) * 1915777810413 * 256396514297486730790140517519931810358581486173768276066085842679420967393214820234486981470137180261518318199711625416281865 := rfl
  have hBridge22 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogH0) = N3.frac (-73159358232078271783304249541366564954993374604824036218964466849454875901737857699998140929164872336987527484343450517741569910127245572) (491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73159358232078271783304249541366564954993374604824036218964466849454875901737857699998140929164872336987527484343450517741569910127245572 : Int) * (491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245 : Int) = (-146318716464156543566608499082733129909986749209648072437928933698909751803475715399996281858329744673975054968686901035483139820254491144 : Int) * 1 * 491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogH0)) = N3.frac (-146318716464156543566608499082733129909986749209648072437928933698909751803475715399996281858329744673975054968686901035483139820254491144) (491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2444227716979262948971104007379378242118962591948901683257074787542324523846069542581496707231907114201847916467196147311740409857116614004601580081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4682597223785298234906438986464555042895999127870922049130448798669221645858095913742908229389112313455813737527951161438275438524318068963340106594018255183453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283245445139 : Int) * (266658367860158176262580766338228711559392010108352520735930777793665065965424773069965717577792656536736412308063381662096712543888271921 : Int) * (4682597223785298234906438986464555042895999127870922049130448798669221645858095913742908229389112313455813737527951161438275438524318068963340106594018255183453 : Int) = (75529768104589713538445112510411338438430424739340297357781441027657157903650538631420499266791437861793243210507250937906233028562158654145119642019 : Int) * 1915777810413 * 2444227716979262948971104007379378242118962591948901683257074787542324523846069542581496707231907114201847916467196147311740409857116614004601580081 := rfl
  have hBridge32 : ((-q11EdgeS002G022082F04LogY) * q11EdgeS002G022082F04LogP6) = N3.frac (75529768104589713538445112510411338438430424739340297357781441027657157903650538631420499266791437861793243210507250937906233028562158654145119642019) (4682597223785298234906438986464555042895999127870922049130448798669221645858095913742908229389112313455813737527951161438275438524318068963340106594018255183453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915777810413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283245445139 : Int) * (-283245445139 : Int) * (3670204618870828571230569 : Int) = (80227982191990258729321 : Int) * 1915777810413 * 1915777810413 := rfl
  have hBridge37 : (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) = N3.frac (80227982191990258729321) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G022082F04LogY ^ 2) = (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogY) := pow_two q11EdgeS002G022082F04LogY
  have hBridge39 : (q11EdgeS002G022082F04LogY ^ 2) = N3.frac (80227982191990258729321) (3670204618870828571230569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3670204618870828571230569 - (80227982191990258729321 : Int) * 1) * (3670204618870828571230569 : Int) = (3589976636678838312501248 : Int) * 1 * 3670204618870828571230569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G022082F04LogY ^ 2)) = N3.frac (3589976636678838312501248) (3670204618870828571230569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4682597223785298234906438986464555042895999127870922049130448798669221645858095913742908229389112313455813737527951161438275438524318068963340106594018255183453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3670204618870828571230569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4580239081476140054790622424504186313696429389730949992061173050368371692173065435422904788261040099115546351724340011063687054482672143049780357513386683006976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3589976636678838312501248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (75529768104589713538445112510411338438430424739340297357781441027657157903650538631420499266791437861793243210507250937906233028562158654145119642019 : Int) * 3670204618870828571230569 * (4580239081476140054790622424504186313696429389730949992061173050368371692173065435422904788261040099115546351724340011063687054482672143049780357513386683006976 : Int) = (75529768104589713538445112510411338438430424739340297357781441027657157903650538631420499266791437861793243210507250937906233028562158654145119642019 : Int) * 4682597223785298234906438986464555042895999127870922049130448798669221645858095913742908229389112313455813737527951161438275438524318068963340106594018255183453 * (3589976636678838312501248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G022082F04LogY) * q11EdgeS002G022082F04LogP6) / ((1 : Rat) - (q11EdgeS002G022082F04LogY ^ 2))) = N3.frac (75529768104589713538445112510411338438430424739340297357781441027657157903650538631420499266791437861793243210507250937906233028562158654145119642019) (4580239081476140054790622424504186313696429389730949992061173050368371692173065435422904788261040099115546351724340011063687054482672143049780357513386683006976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4580239081476140054790622424504186313696429389730949992061173050368371692173065435422904788261040099115546351724340011063687054482672143049780357513386683006976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2290119540738070027395311212252093156848214694865474996030586525184185846086532717711452394130520049557773175862170005531843527241336071524890178756693341503488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (75529768104589713538445112510411338438430424739340297357781441027657157903650538631420499266791437861793243210507250937906233028562158654145119642019 : Int) * (2290119540738070027395311212252093156848214694865474996030586525184185846086532717711452394130520049557773175862170005531843527241336071524890178756693341503488 : Int) = (75529768104589713538445112510411338438430424739340297357781441027657157903650538631420499266791437861793243210507250937906233028562158654145119642019 : Int) * 1 * 4580239081476140054790622424504186313696429389730949992061173050368371692173065435422904788261040099115546351724340011063687054482672143049780357513386683006976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G022082F04LogY) * q11EdgeS002G022082F04LogP6) / ((1 : Rat) - (q11EdgeS002G022082F04LogY ^ 2)))) = N3.frac (75529768104589713538445112510411338438430424739340297357781441027657157903650538631420499266791437861793243210507250937906233028562158654145119642019) (2290119540738070027395311212252093156848214694865474996030586525184185846086532717711452394130520049557773175862170005531843527241336071524890178756693341503488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G022082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G022082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G022082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G022082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408133091319 : Int) * 1099511627776 - (816266182637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G022082F04LogUp - q11EdgeS002G022082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816266182637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816266182637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816266182637 : Int) = (1 : Int) * 1099511627776 * (816266182637 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G022082F04LogUp - q11EdgeS002G022082F04LogDown) / q11EdgeS002G022082F04LogDown) = N3.frac (1) (816266182637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2290119540738070027395311212252093156848214694865474996030586525184185846086532717711452394130520049557773175862170005531843527241336071524890178756693341503488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (881696023184156960547194816717055865386562657523207873471775812195911550743315096318909171740250219079742672706935452129759757987914387537082718821326936478842880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146318716464156543566608499082733129909986749209648072437928933698909751803475715399996281858329744673975054968686901035483139820254491144 : Int) * 2290119540738070027395311212252093156848214694865474996030586525184185846086532717711452394130520049557773175862170005531843527241336071524890178756693341503488 - (75529768104589713538445112510411338438430424739340297357781441027657157903650538631420499266791437861793243210507250937906233028562158654145119642019 : Int) * 491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245) * (881696023184156960547194816717055865386562657523207873471775812195911550743315096318909171740250219079742672706935452129759757987914387537082718821326936478842880 : Int) = (-262640386836657597431525650709689308132436713266306702780429165424312928189913753889252243375791352987323707520389384046055269628602730361648584397463287114651171 : Int) * 491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245 * 2290119540738070027395311212252093156848214694865474996030586525184185846086532717711452394130520049557773175862170005531843527241336071524890178756693341503488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082F04LogY) * q11EdgeS002G022082F04LogP6) / ((1 : Rat) - (q11EdgeS002G022082F04LogY ^ 2))))) = N3.frac (-262640386836657597431525650709689308132436713266306702780429165424312928189913753889252243375791352987323707520389384046055269628602730361648584397463287114651171) (881696023184156960547194816717055865386562657523207873471775812195911550743315096318909171740250219079742672706935452129759757987914387537082718821326936478842880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G022082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (881696023184156960547194816717055865386562657523207873471775812195911550743315096318909171740250219079742672706935452129759757987914387537082718821326936478842880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (84085085218826004080504876777368151224762216331787860247781354159918932985621938354388158010506650836920039435094399655319190787116469148357650644428914688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-262640386836657597431525650709689308132436713266306702780429165424312928189913753889252243375791352987323707520389384046055269628602730361648584397463287114651171 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 881696023184156960547194816717055865386562657523207873471775812195911550743315096318909171740250219079742672706935452129759757987914387537082718821326936478842880) * (84085085218826004080504876777368151224762216331787860247781354159918932985621938354388158010506650836920039435094399655319190787116469148357650644428914688000000000000000000000 : Int) = (324652699341719610684774156863587861776977451951763000012346528137960989421081340438843593859411426675586020699321132055501341682443616521586815063924583574965704586166828679501 : Int) * 881696023184156960547194816717055865386562657523207873471775812195911550743315096318909171740250219079742672706935452129759757987914387537082718821326936478842880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082F04LogY) * q11EdgeS002G022082F04LogP6) / ((1 : Rat) - (q11EdgeS002G022082F04LogY ^ 2))))) + ((q11EdgeS002G022082F04LogK : Rat) * L2.lo)) = N3.frac (324652699341719610684774156863587861776977451951763000012346528137960989421081340438843593859411426675586020699321132055501341682443616521586815063924583574965704586166828679501) (84085085218826004080504876777368151224762216331787860247781354159918932985621938354388158010506650836920039435094399655319190787116469148357650644428914688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2290119540738070027395311212252093156848214694865474996030586525184185846086532717711452394130520049557773175862170005531843527241336071524890178756693341503488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (293898674394718986849064938905685288462187552507735957823925270731970516914438365439636390580083406359914224235645150709919919329304795845694239607108978826280960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146318716464156543566608499082733129909986749209648072437928933698909751803475715399996281858329744673975054968686901035483139820254491144 : Int) * 2290119540738070027395311212252093156848214694865474996030586525184185846086532717711452394130520049557773175862170005531843527241336071524890178756693341503488 + (75529768104589713538445112510411338438430424739340297357781441027657157903650538631420499266791437861793243210507250937906233028562158654145119642019 : Int) * 491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245) * (293898674394718986849064938905685288462187552507735957823925270731970516914438365439636390580083406359914224235645150709919919329304795845694239607108978826280960 : Int) = (-87546795592833225330330523761695523833139994222905091910379045486273739532872580767813776209865856183964766788936195591321562135471643643218574077923848330098847 : Int) * 491198752758364578022056990062929628733830391966621221159127648975679086007255356701766876591213110948153446363533745788025710969340060245 * 2290119540738070027395311212252093156848214694865474996030586525184185846086532717711452394130520049557773175862170005531843527241336071524890178756693341503488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F04LogY) * q11EdgeS002G022082F04LogP6) / ((1 : Rat) - (q11EdgeS002G022082F04LogY ^ 2))))) = N3.frac (-87546795592833225330330523761695523833139994222905091910379045486273739532872580767813776209865856183964766788936195591321562135471643643218574077923848330098847) (293898674394718986849064938905685288462187552507735957823925270731970516914438365439636390580083406359914224235645150709919919329304795845694239607108978826280960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (293898674394718986849064938905685288462187552507735957823925270731970516914438365439636390580083406359914224235645150709919919329304795845694239607108978826280960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816266182637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (293898674394718986849064938905685288462187552507735957823925270731970516914438365439636390580083406359914224235645150709919919329304795845694239607108978826280960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-87546795592833225330330523761695523833139994222905091910379045486273739532872580767813776209865856183964766788936195591321562135471643643218574077923848330098847 : Int) * 816266182637 + (1 : Int) * 293898674394718986849064938905685288462187552507735957823925270731970516914438365439636390580083406359914224235645150709919919329304795845694239607108978826280960) * (293898674394718986849064938905685288462187552507735957823925270731970516914438365439636390580083406359914224235645150709919919329304795845694239607108978826280960 : Int) = (-87546795592473172836859263490241729676089373681062109779638565611116741309642302867219884715337019377927377430431450869619833271019044487673748218944871093188767 : Int) * 293898674394718986849064938905685288462187552507735957823925270731970516914438365439636390580083406359914224235645150709919919329304795845694239607108978826280960 * 816266182637 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F04LogY) * q11EdgeS002G022082F04LogP6) / ((1 : Rat) - (q11EdgeS002G022082F04LogY ^ 2))))) + ((q11EdgeS002G022082F04LogUp - q11EdgeS002G022082F04LogDown) / q11EdgeS002G022082F04LogDown)) = N3.frac (-87546795592473172836859263490241729676089373681062109779638565611116741309642302867219884715337019377927377430431450869619833271019044487673748218944871093188767) (293898674394718986849064938905685288462187552507735957823925270731970516914438365439636390580083406359914224235645150709919919329304795845694239607108978826280960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G022082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (293898674394718986849064938905685288462187552507735957823925270731970516914438365439636390580083406359914224235645150709919919329304795845694239607108978826280960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (28028361739608668026834958925789383741587405443929286749260451386639644328540646118129386003502216945640013145031466551773063595705489716119216881476304896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-87546795592473172836859263490241729676089373681062109779638565611116741309642302867219884715337019377927377430431450869619833271019044487673748218944871093188767 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 293898674394718986849064938905685288462187552507735957823925270731970516914438365439636390580083406359914224235645150709919919329304795845694239607108978826280960) * (28028361739608668026834958925789383741587405443929286749260451386639644328540646118129386003502216945640013145031466551773063595705489716119216881476304896000000000000000000000 : Int) = (108217566449122998042431370399856698302396483348246927377169786307780195106945526646956655543057192065215044106408757731563821614961216799062095013086128286595018794834539003793 : Int) * 293898674394718986849064938905685288462187552507735957823925270731970516914438365439636390580083406359914224235645150709919919329304795845694239607108978826280960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F04LogY) * q11EdgeS002G022082F04LogP6) / ((1 : Rat) - (q11EdgeS002G022082F04LogY ^ 2))))) + ((q11EdgeS002G022082F04LogUp - q11EdgeS002G022082F04LogDown) / q11EdgeS002G022082F04LogDown)) + ((q11EdgeS002G022082F04LogK : Rat) * L2.hi)) = N3.frac (108217566449122998042431370399856698302396483348246927377169786307780195106945526646956655543057192065215044106408757731563821614961216799062095013086128286595018794834539003793) (28028361739608668026834958925789383741587405443929286749260451386639644328540646118129386003502216945640013145031466551773063595705489716119216881476304896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (84085085218826004080504876777368151224762216331787860247781354159918932985621938354388158010506650836920039435094399655319190787116469148357650644428914688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4245216818013 : Int) * 84085085218826004080504876777368151224762216331787860247781354159918932985621938354388158010506650836920039435094399655319190787116469148357650644428914688000000000000000000000 ≤ (324652699341719610684774156863587861776977451951763000012346528137960989421081340438843593859411426675586020699321132055501341682443616521586815063924583574965704586166828679501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69983964856368352673971930966125288149763232115945200628400344704509495391996378579994953484740705855082417468673885878897249371696379808380284051096497967038253693865113419776 rfl
  have hInt115 : (324652699341719610684774156863587861776977451951763000012346528137960989421081340438843593859411426675586020699321132055501341682443616521586815063924583574965704586166828679501 : Int) * 1099511627776 < ((4245216818013 : Int)+1) * 84085085218826004080504876777368151224762216331787860247781354159918932985621938354388158010506650836920039435094399655319190787116469148357650644428914688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14101120362457651406532945811242863074998984215842659619381009455409437593625559774393204525765944981837621966420513776421941415420089339977366593332416720961746306134886580223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082F04LogY) * q11EdgeS002G022082F04LogP6) / ((1 : Rat) - (q11EdgeS002G022082F04LogY ^ 2))))) + ((q11EdgeS002G022082F04LogK : Rat) * L2.lo))) = N3.frac (4245216818013) 1099511627776 := root129_rdn_cert (4245216818013 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (28028361739608668026834958925789383741587405443929286749260451386639644328540646118129386003502216945640013145031466551773063595705489716119216881476304896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4245216818088 : Int)-1) * 28028361739608668026834958925789383741587405443929286749260451386639644328540646118129386003502216945640013145031466551773063595705489716119216881476304896000000000000000000000 < (108217566449122998042431370399856698302396483348246927377169786307780195106945526646956655543057192065215044106408757731563821614961216799062095013086128286595018794834539003793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19750147826380524677875135418597294897589412135544807173781375555829053104575238305071642868195841621792478644547872020546547224677594404006851996267501649837760647002868154367 rfl
  have hInt119 : (108217566449122998042431370399856698302396483348246927377169786307780195106945526646956655543057192065215044106408757731563821614961216799062095013086128286595018794834539003793 : Int) * 1099511627776 ≤ (4245216818088 : Int) * 28028361739608668026834958925789383741587405443929286749260451386639644328540646118129386003502216945640013145031466551773063595705489716119216881476304896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8278213913228143348959823507192088843997993308384479575479075830810591223965407813057743135306375323847534500483594531226516371027895312112364885208803246162239352997131845632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F04LogY) * q11EdgeS002G022082F04LogP6) / ((1 : Rat) - (q11EdgeS002G022082F04LogY ^ 2))))) + ((q11EdgeS002G022082F04LogUp - q11EdgeS002G022082F04LogDown) / q11EdgeS002G022082F04LogDown)) + ((q11EdgeS002G022082F04LogK : Rat) * L2.hi))) = N3.frac (4245216818088) 1099511627776 := root129_rup_cert (4245216818088 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G022082F04LogPositive.lo = N3.frac (4245216818013) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G022082F04LogPositive.hi = N3.frac (530652102261) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4245216818013 : Int) * 1099511627776 = (4245216818013 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082F04LogY) * q11EdgeS002G022082F04LogP6) / ((1 : Rat) - (q11EdgeS002G022082F04LogY ^ 2))))) + ((q11EdgeS002G022082F04LogK : Rat) * L2.lo))) = q11EdgeS002G022082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4245216818088 : Int) * 137438953472 = (530652102261 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G022082F04LogY * q11EdgeS002G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082F04LogY) * q11EdgeS002G022082F04LogP6) / ((1 : Rat) - (q11EdgeS002G022082F04LogY ^ 2))))) + ((q11EdgeS002G022082F04LogUp - q11EdgeS002G022082F04LogDown) / q11EdgeS002G022082F04LogDown)) + ((q11EdgeS002G022082F04LogK : Rat) * L2.hi))) = q11EdgeS002G022082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G022082F04LogValue : QI := ⟨((4245216818013 : Rat) / 1099511627776), ((530652102261 : Rat) / 137438953472)⟩
theorem q11EdgeS002G022082F04LogValue_exact : logI q11EdgeS002G022082F04LogArgument = q11EdgeS002G022082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082F04LogArgument q11EdgeS002G022082F04LogK q11EdgeS002G022082F04LogPositive q11EdgeS002G022082F04LogValue q11EdgeS002G022082F04LogK_exact q11EdgeS002G022082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F04LogArgument = N3.frac (1202612912539232696050594122816419203384588921) (25311268500262949416796221301077248025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt7 : (0 : Int) * 25311268500262949416796221301077248025000000 < (1202612912539232696050594122816419203384588921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1202612912539232696050594122816419203384588920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082F04LogPositive.lo = N3.frac (4245216818013) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G022082F04LogPositive.hi = N3.frac (530652102261) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G022082F04LogValue.lo = N3.frac (4245216818013) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G022082F04LogValue.hi = N3.frac (530652102261) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4245216818013 : Int) * 1099511627776 = (4245216818013 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G022082F04LogPositive.lo = q11EdgeS002G022082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530652102261 : Int) * 137438953472 = (530652102261 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G022082F04LogPositive.hi = q11EdgeS002G022082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082F04AtanMagnitude : Rat := ((34666976731880472889589 : Rat) / 902018187450000000000)
def q11EdgeS002G022082F04AtanReduced : Rat := ((902018187450000000000 : Rat) / 34666976731880472889589)
def q11EdgeS002G022082F04AtanRatio : Rat := ((902018187450000000000 : Rat) / 34666976731880472889589)
def q11EdgeS002G022082F04AtanDown : Rat := ((28608767739 : Rat) / 1099511627776)
def q11EdgeS002G022082F04AtanUp : Rat := ((7152191935 : Rat) / 274877906944)
def q11EdgeS002G022082F04AtanIndex : Nat := 0
theorem q11EdgeS002G022082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082F04AtanArgument = q11EdgeS002G022082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082F04AtanArgument = N3.frac (34666976731880472889589) (902018187450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (0 : Int) * 902018187450000000000 ≤ (34666976731880472889589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34666976731880472889589 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082F04AtanMagnitude = N3.frac (34666976731880472889589) (902018187450000000000) := rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34666976731880472889589 : Int) * 902018187450000000000 = (34666976731880472889589 : Int) * 902018187450000000000 := rfl
  have hBridge11 : q11EdgeS002G022082F04AtanArgument = q11EdgeS002G022082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082F04AtanMagnitude = q11EdgeS002G022082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G022082F04AtanMagnitude = N3.frac (34666976731880472889589) (902018187450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt5 : (1 : Int) * 902018187450000000000 < (34666976731880472889589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33764958544430472889588 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (902018187450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34666976731880472889589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34666976731880472889589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 902018187450000000000 * (34666976731880472889589 : Int) = (902018187450000000000 : Int) * 1 * (34666976731880472889589 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082F04AtanMagnitude) = N3.frac (902018187450000000000) (34666976731880472889589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082F04AtanReduced = N3.frac (902018187450000000000) (34666976731880472889589) := rfl
  have hInt14 : (34666976731880472889589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34666976731880472889589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (902018187450000000000 : Int) * 34666976731880472889589 = (902018187450000000000 : Int) * 34666976731880472889589 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082F04AtanMagnitude) = q11EdgeS002G022082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082F04AtanIndex_exact : atIdx q11EdgeS002G022082F04AtanReduced = q11EdgeS002G022082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G022082F04AtanReduced = N3.frac (902018187450000000000) (34666976731880472889589) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34666976731880472889589 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34666976731880472889588 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (902018187450000000000 : Int) * 8 < (1 : Int) * 34666976731880472889589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27450831232280472889588 rfl
  have hBridge13 : q11EdgeS002G022082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G022082F04AtanIndex]
theorem q11EdgeS002G022082F04AtanRatio_exact : (q11EdgeS002G022082F04AtanReduced - (q11EdgeS002G022082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082F04AtanReduced * ((q11EdgeS002G022082F04AtanIndex : Rat) / 4)) = q11EdgeS002G022082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G022082F04AtanReduced = N3.frac (902018187450000000000) (34666976731880472889589) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G022082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G022082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34666976731880472889589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34666976731880472889589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((902018187450000000000 : Int) * 1 - (0 : Int) * 34666976731880472889589) * (34666976731880472889589 : Int) = (902018187450000000000 : Int) * 34666976731880472889589 * 1 := rfl
  have hBridge16 : (q11EdgeS002G022082F04AtanReduced - ((q11EdgeS002G022082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (902018187450000000000) (34666976731880472889589) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34666976731880472889589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902018187450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34666976731880472889589 * 1 := rfl
  have hBridge22 : (q11EdgeS002G022082F04AtanReduced * ((q11EdgeS002G022082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082F04AtanReduced * ((q11EdgeS002G022082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34666976731880472889589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34666976731880472889589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (902018187450000000000 : Int) * 1 * (34666976731880472889589 : Int) = (902018187450000000000 : Int) * 34666976731880472889589 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082F04AtanReduced - ((q11EdgeS002G022082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082F04AtanReduced * ((q11EdgeS002G022082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (902018187450000000000) (34666976731880472889589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082F04AtanRatio = N3.frac (902018187450000000000) (34666976731880472889589) := rfl
  have hInt35 : (34666976731880472889589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34666976731880472889589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (902018187450000000000 : Int) * 34666976731880472889589 = (902018187450000000000 : Int) * 34666976731880472889589 := rfl
  have hBridge38 : ((q11EdgeS002G022082F04AtanReduced - ((q11EdgeS002G022082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082F04AtanReduced * ((q11EdgeS002G022082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082F04AtanDown_exact : rdn q11EdgeS002G022082F04AtanRatio = q11EdgeS002G022082F04AtanDown := by
  have hBridge1 : q11EdgeS002G022082F04AtanRatio = N3.frac (902018187450000000000) (34666976731880472889589) := rfl
  have hInt2 : 0 < (34666976731880472889589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28608767739 : Int) * 34666976731880472889589 ≤ (902018187450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31020869003462107830729 rfl
  have hInt4 : (902018187450000000000 : Int) * 1099511627776 < ((28608767739 : Int)+1) * 34666976731880472889589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3646107728418365058859 rfl
  have hBridge5 : (rdn q11EdgeS002G022082F04AtanRatio) = N3.frac (28608767739) 1099511627776 := root129_rdn_cert (28608767739 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28608767739 : Int) * 1099511627776 = (28608767739 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082F04AtanRatio) = q11EdgeS002G022082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082F04AtanUp_exact : rup q11EdgeS002G022082F04AtanRatio = q11EdgeS002G022082F04AtanUp := by
  have hBridge1 : q11EdgeS002G022082F04AtanRatio = N3.frac (902018187450000000000) (34666976731880472889589) := rfl
  have hInt2 : 0 < (34666976731880472889589 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28608767740 : Int)-1) * 34666976731880472889589 < (902018187450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31020869003462107830728 rfl
  have hInt4 : (902018187450000000000 : Int) * 1099511627776 ≤ (28608767740 : Int) * 34666976731880472889589 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3646107728418365058860 rfl
  have hBridge5 : (rup q11EdgeS002G022082F04AtanRatio) = N3.frac (28608767740) 1099511627776 := root129_rup_cert (28608767740 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082F04AtanUp = N3.frac (7152191935) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28608767740 : Int) * 274877906944 = (7152191935 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082F04AtanRatio) = q11EdgeS002G022082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082F04AtanH0 : Rat := ((993941938824860935228097630730589786168964508432110118765775987509427441566319217367160349509068638993220657204628569911797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G022082F04AtanH1 : Rat := ((822021122002042856333387209291935555109116791694519087061563707703391051230911055537778944357908809 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G022082F04AtanH2 : Rat := ((135981468549077944624521752427216316879967267585862673618492634409757851077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G022082F04AtanH3 : Rat := ((16068057325353425814082429980090121810906669178135 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G022082F04AtanH4 : Rat := ((13290817861437024497218847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G022082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082F04AtanP1 : Rat := ((818461591544047172121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G022082F04AtanP2 : Rat := ((669879376832814709442396334514856999638641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G022082F04AtanP3 : Rat := ((548270540905120048726496990868506075600232437051936354929527561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G022082F04AtanP4 : Rat := ((448738379505920172463367869282622369673359210589549073754763936361091578804580326881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G022082F04AtanP5 : Rat := ((367275128277312064665718426517999037081991610961553331869773525996355943114264973007662476192797850084601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G022082F04AtanP6 : Rat := ((300600586024392916579447937590358077146553964188104531391764120753933057658635334405691285996058117358758175785726674658608721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G022082F04AtanH6_exact : hsum (-q11EdgeS002G022082F04AtanDown ^ 2) 6 0 = q11EdgeS002G022082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge8 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (-818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082F04AtanH5_exact : hsum (-q11EdgeS002G022082F04AtanDown ^ 2) 5 1 = q11EdgeS002G022082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge8 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (-818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-818461591544047172121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH6)) = q11EdgeS002G022082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F04AtanDown ^ 2) 5 0 q11EdgeS002G022082F04AtanH6 q11EdgeS002G022082F04AtanH5 q11EdgeS002G022082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e1dd6035859cf97f : q11EdgeS002G022082F04AtanH4 = N3.frac (13290817861437024497218847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanH4_exact : hsum (-q11EdgeS002G022082F04AtanDown ^ 2) 4 2 = q11EdgeS002G022082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge8 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (-818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F04AtanH4 = N3.frac (13290817861437024497218847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1dd6035859cf97f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-818461591544047172121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-818461591544047172121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH5) = N3.frac (-818461591544047172121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-818461591544047172121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290817861437024497218847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH5)) = N3.frac (13290817861437024497218847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290817861437024497218847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290817861437024497218847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH5)) = q11EdgeS002G022082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F04AtanDown ^ 2) 4 1 q11EdgeS002G022082F04AtanH5 q11EdgeS002G022082F04AtanH4 q11EdgeS002G022082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_877193fa5b821750 : q11EdgeS002G022082F04AtanH3 = N3.frac (16068057325353425814082429980090121810906669178135) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanH3_exact : hsum (-q11EdgeS002G022082F04AtanDown ^ 2) 3 3 = q11EdgeS002G022082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge8 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (-818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F04AtanH3 = N3.frac (16068057325353425814082429980090121810906669178135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_877193fa5b821750
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F04AtanH4 = N3.frac (13290817861437024497218847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1dd6035859cf97f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-818461591544047172121 : Int) * (13290817861437024497218847 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1208669326643755165443311398427343615512684943 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH4) = N3.frac (-1208669326643755165443311398427343615512684943) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1208669326643755165443311398427343615512684943 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068057325353425814082429980090121810906669178135 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH4)) = N3.frac (16068057325353425814082429980090121810906669178135) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068057325353425814082429980090121810906669178135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068057325353425814082429980090121810906669178135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH4)) = q11EdgeS002G022082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F04AtanDown ^ 2) 3 2 q11EdgeS002G022082F04AtanH4 q11EdgeS002G022082F04AtanH3 q11EdgeS002G022082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e1c422cc08c9cba1 : q11EdgeS002G022082F04AtanH2 = N3.frac (135981468549077944624521752427216316879967267585862673618492634409757851077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanH2_exact : hsum (-q11EdgeS002G022082F04AtanDown ^ 2) 2 4 = q11EdgeS002G022082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge8 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (-818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F04AtanH2 = N3.frac (135981468549077944624521752427216316879967267585862673618492634409757851077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e1c422cc08c9cba1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F04AtanH3 = N3.frac (16068057325353425814082429980090121810906669178135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_877193fa5b821750
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-818461591544047172121 : Int) * (16068057325353425814082429980090121810906669178135 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-13151087771529750678431025997681767749798494711997231374208617954774335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH3) = N3.frac (-13151087771529750678431025997681767749798494711997231374208617954774335) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-13151087771529750678431025997681767749798494711997231374208617954774335 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135981468549077944624521752427216316879967267585862673618492634409757851077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH3)) = N3.frac (135981468549077944624521752427216316879967267585862673618492634409757851077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135981468549077944624521752427216316879967267585862673618492634409757851077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135981468549077944624521752427216316879967267585862673618492634409757851077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH3)) = q11EdgeS002G022082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F04AtanDown ^ 2) 2 3 q11EdgeS002G022082F04AtanH3 q11EdgeS002G022082F04AtanH2 q11EdgeS002G022082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e50a957a4f796fe2 : q11EdgeS002G022082F04AtanH1 = N3.frac (822021122002042856333387209291935555109116791694519087061563707703391051230911055537778944357908809) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanH1_exact : hsum (-q11EdgeS002G022082F04AtanDown ^ 2) 1 5 = q11EdgeS002G022082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge8 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (-818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F04AtanH1 = N3.frac (822021122002042856333387209291935555109116791694519087061563707703391051230911055537778944357908809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e50a957a4f796fe2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F04AtanH2 = N3.frac (135981468549077944624521752427216316879967267585862673618492634409757851077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e1c422cc08c9cba1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-818461591544047172121 : Int) * (135981468549077944624521752427216316879967267585862673618492634409757851077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-111295609169175129565382527780669670974816470930743122682437102721181064878518740353819704224317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH2) = N3.frac (-111295609169175129565382527780669670974816470930743122682437102721181064878518740353819704224317) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-111295609169175129565382527780669670974816470930743122682437102721181064878518740353819704224317 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822021122002042856333387209291935555109116791694519087061563707703391051230911055537778944357908809 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH2)) = N3.frac (822021122002042856333387209291935555109116791694519087061563707703391051230911055537778944357908809) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822021122002042856333387209291935555109116791694519087061563707703391051230911055537778944357908809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822021122002042856333387209291935555109116791694519087061563707703391051230911055537778944357908809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH2)) = q11EdgeS002G022082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F04AtanDown ^ 2) 1 4 q11EdgeS002G022082F04AtanH2 q11EdgeS002G022082F04AtanH1 q11EdgeS002G022082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_efaefb15a619679d : q11EdgeS002G022082F04AtanH0 = N3.frac (993941938824860935228097630730589786168964508432110118765775987509427441566319217367160349509068638993220657204628569911797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanH0_exact : hsum (-q11EdgeS002G022082F04AtanDown ^ 2) 0 6 = q11EdgeS002G022082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge8 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (-818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082F04AtanH0 = N3.frac (993941938824860935228097630730589786168964508432110118765775987509427441566319217367160349509068638993220657204628569911797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_efaefb15a619679d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082F04AtanH1 = N3.frac (822021122002042856333387209291935555109116791694519087061563707703391051230911055537778944357908809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e50a957a4f796fe2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-818461591544047172121 : Int) * (822021122002042856333387209291935555109116791694519087061563707703391051230911055537778944357908809 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-224264238598871789431250490569785447972221807140933674027864758721892910164642565253111503784426109602064004879215037963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH1) = N3.frac (-224264238598871789431250490569785447972221807140933674027864758721892910164642565253111503784426109602064004879215037963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-224264238598871789431250490569785447972221807140933674027864758721892910164642565253111503784426109602064004879215037963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993941938824860935228097630730589786168964508432110118765775987509427441566319217367160349509068638993220657204628569911797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH1)) = N3.frac (993941938824860935228097630730589786168964508432110118765775987509427441566319217367160349509068638993220657204628569911797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993941938824860935228097630730589786168964508432110118765775987509427441566319217367160349509068638993220657204628569911797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993941938824860935228097630730589786168964508432110118765775987509427441566319217367160349509068638993220657204628569911797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082F04AtanDown ^ 2)) * q11EdgeS002G022082F04AtanH1)) = q11EdgeS002G022082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082F04AtanDown ^ 2) 0 5 q11EdgeS002G022082F04AtanH1 q11EdgeS002G022082F04AtanH0 q11EdgeS002G022082F04AtanH1_exact hBridge33
theorem q11EdgeS002G022082F04AtanP0_exact : (q11EdgeS002G022082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G022082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_881ee241c680ace9 : q11EdgeS002G022082F04AtanP1 = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanP1_exact : (q11EdgeS002G022082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G022082F04AtanP1 = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_881ee241c680ace9
  have hBridge2 : q11EdgeS002G022082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge10 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (818461591544047172121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F04AtanP0 * (q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (818461591544047172121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (818461591544047172121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F04AtanP0 * (q11EdgeS002G022082F04AtanDown ^ 2)) = q11EdgeS002G022082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F04AtanDown ^ 2) 0 q11EdgeS002G022082F04AtanP0 q11EdgeS002G022082F04AtanP1 q11EdgeS002G022082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3276b924e12f7379 : q11EdgeS002G022082F04AtanP2 = N3.frac (669879376832814709442396334514856999638641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanP2_exact : (q11EdgeS002G022082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G022082F04AtanP2 = N3.frac (669879376832814709442396334514856999638641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3276b924e12f7379
  have hBridge2 : q11EdgeS002G022082F04AtanP1 = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_881ee241c680ace9
  have hBridge3 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge10 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (818461591544047172121 : Int) * (818461591544047172121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (669879376832814709442396334514856999638641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F04AtanP1 * (q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (669879376832814709442396334514856999638641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (669879376832814709442396334514856999638641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (669879376832814709442396334514856999638641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F04AtanP1 * (q11EdgeS002G022082F04AtanDown ^ 2)) = q11EdgeS002G022082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F04AtanDown ^ 2) 1 q11EdgeS002G022082F04AtanP1 q11EdgeS002G022082F04AtanP2 q11EdgeS002G022082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0b7b7d7b03a24915 : q11EdgeS002G022082F04AtanP3 = N3.frac (548270540905120048726496990868506075600232437051936354929527561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanP3_exact : (q11EdgeS002G022082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G022082F04AtanP3 = N3.frac (548270540905120048726496990868506075600232437051936354929527561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b7b7d7b03a24915
  have hBridge2 : q11EdgeS002G022082F04AtanP2 = N3.frac (669879376832814709442396334514856999638641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3276b924e12f7379
  have hBridge3 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge10 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (669879376832814709442396334514856999638641 : Int) * (818461591544047172121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (548270540905120048726496990868506075600232437051936354929527561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F04AtanP2 * (q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (548270540905120048726496990868506075600232437051936354929527561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (548270540905120048726496990868506075600232437051936354929527561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (548270540905120048726496990868506075600232437051936354929527561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F04AtanP2 * (q11EdgeS002G022082F04AtanDown ^ 2)) = q11EdgeS002G022082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F04AtanDown ^ 2) 2 q11EdgeS002G022082F04AtanP2 q11EdgeS002G022082F04AtanP3 q11EdgeS002G022082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_edb50bdccc8417b8 : q11EdgeS002G022082F04AtanP4 = N3.frac (448738379505920172463367869282622369673359210589549073754763936361091578804580326881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanP4_exact : (q11EdgeS002G022082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G022082F04AtanP4 = N3.frac (448738379505920172463367869282622369673359210589549073754763936361091578804580326881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edb50bdccc8417b8
  have hBridge2 : q11EdgeS002G022082F04AtanP3 = N3.frac (548270540905120048726496990868506075600232437051936354929527561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b7b7d7b03a24915
  have hBridge3 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge10 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (548270540905120048726496990868506075600232437051936354929527561 : Int) * (818461591544047172121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (448738379505920172463367869282622369673359210589549073754763936361091578804580326881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F04AtanP3 * (q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (448738379505920172463367869282622369673359210589549073754763936361091578804580326881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (448738379505920172463367869282622369673359210589549073754763936361091578804580326881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (448738379505920172463367869282622369673359210589549073754763936361091578804580326881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F04AtanP3 * (q11EdgeS002G022082F04AtanDown ^ 2)) = q11EdgeS002G022082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F04AtanDown ^ 2) 3 q11EdgeS002G022082F04AtanP3 q11EdgeS002G022082F04AtanP4 q11EdgeS002G022082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_52e93d73b4d1e1ec : q11EdgeS002G022082F04AtanP5 = N3.frac (367275128277312064665718426517999037081991610961553331869773525996355943114264973007662476192797850084601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanP5_exact : (q11EdgeS002G022082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G022082F04AtanP5 = N3.frac (367275128277312064665718426517999037081991610961553331869773525996355943114264973007662476192797850084601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_52e93d73b4d1e1ec
  have hBridge2 : q11EdgeS002G022082F04AtanP4 = N3.frac (448738379505920172463367869282622369673359210589549073754763936361091578804580326881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edb50bdccc8417b8
  have hBridge3 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge10 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (448738379505920172463367869282622369673359210589549073754763936361091578804580326881 : Int) * (818461591544047172121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (367275128277312064665718426517999037081991610961553331869773525996355943114264973007662476192797850084601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F04AtanP4 * (q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (367275128277312064665718426517999037081991610961553331869773525996355943114264973007662476192797850084601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (367275128277312064665718426517999037081991610961553331869773525996355943114264973007662476192797850084601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (367275128277312064665718426517999037081991610961553331869773525996355943114264973007662476192797850084601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F04AtanP4 * (q11EdgeS002G022082F04AtanDown ^ 2)) = q11EdgeS002G022082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F04AtanDown ^ 2) 4 q11EdgeS002G022082F04AtanP4 q11EdgeS002G022082F04AtanP5 q11EdgeS002G022082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c66d48d1092be6ca : q11EdgeS002G022082F04AtanP6 = N3.frac (300600586024392916579447937590358077146553964188104531391764120753933057658635334405691285996058117358758175785726674658608721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanP6_exact : (q11EdgeS002G022082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G022082F04AtanP6 = N3.frac (300600586024392916579447937590358077146553964188104531391764120753933057658635334405691285996058117358758175785726674658608721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c66d48d1092be6ca
  have hBridge2 : q11EdgeS002G022082F04AtanP5 = N3.frac (367275128277312064665718426517999037081991610961553331869773525996355943114264973007662476192797850084601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_52e93d73b4d1e1ec
  have hBridge3 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28608767739 : Int) * (28608767739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (818461591544047172121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082F04AtanDown ^ 2) = (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanDown) := pow_two q11EdgeS002G022082F04AtanDown
  have hBridge10 : (q11EdgeS002G022082F04AtanDown ^ 2) = N3.frac (818461591544047172121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (367275128277312064665718426517999037081991610961553331869773525996355943114264973007662476192797850084601 : Int) * (818461591544047172121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (300600586024392916579447937590358077146553964188104531391764120753933057658635334405691285996058117358758175785726674658608721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082F04AtanP5 * (q11EdgeS002G022082F04AtanDown ^ 2)) = N3.frac (300600586024392916579447937590358077146553964188104531391764120753933057658635334405691285996058117358758175785726674658608721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300600586024392916579447937590358077146553964188104531391764120753933057658635334405691285996058117358758175785726674658608721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (300600586024392916579447937590358077146553964188104531391764120753933057658635334405691285996058117358758175785726674658608721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082F04AtanP5 * (q11EdgeS002G022082F04AtanDown ^ 2)) = q11EdgeS002G022082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082F04AtanDown ^ 2) 5 q11EdgeS002G022082F04AtanP5 q11EdgeS002G022082F04AtanP6 q11EdgeS002G022082F04AtanP5_exact hBridge19
def q11EdgeS002G022082F04AtanSeries : QI := ⟨((446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789 : Rat) / (5005 * 2 ^ 520)), ((446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G022082F04AtanShifted : QI := ⟨((446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789 : Rat) / (5005 * 2 ^ 520)), ((446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G022082F04AtanPositive : QI := ⟨((506173377210111085283237883151083345400585968148787682570887166221569378179409258448721538775147828640735582686364133174983100908567775680659562842761536669182877926149468673 : Rat) / (95462799072265625 * 2 ^ 520)), ((506173377210409096139615469083781387142429715611385506857012670955549029407871636540150421521506585628095464819314828601355515386317389181631947130311517838639642767782170111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G022082F04AtanValue : QI := ⟨((1698506512011 : Rat) / 1099511627776), ((1698506512013 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2c82556967409894 : q11EdgeS002G022082F04AtanSeries.lo = N3.frac (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3afda5e8b4a45ed2 : q11EdgeS002G022082F04AtanSeries.hi = N3.frac (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanSeries_exact : atser q11EdgeS002G022082F04AtanRatio = q11EdgeS002G022082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082F04AtanRatio q11EdgeS002G022082F04AtanDown q11EdgeS002G022082F04AtanUp q11EdgeS002G022082F04AtanH0 q11EdgeS002G022082F04AtanP6 q11EdgeS002G022082F04AtanSeries
    q11EdgeS002G022082F04AtanDown_exact q11EdgeS002G022082F04AtanUp_exact q11EdgeS002G022082F04AtanH0_exact q11EdgeS002G022082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F04AtanDown = N3.frac (28608767739) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082F04AtanUp = N3.frac (7152191935) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G022082F04AtanH0 = N3.frac (993941938824860935228097630730589786168964508432110118765775987509427441566319217367160349509068638993220657204628569911797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_efaefb15a619679d
  have hBridge7 : q11EdgeS002G022082F04AtanP6 = N3.frac (300600586024392916579447937590358077146553964188104531391764120753933057658635334405691285996058117358758175785726674658608721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c66d48d1092be6ca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28608767739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28608767739 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G022082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (28608767739 : Int) * (993941938824860935228097630730589786168964508432110118765775987509427441566319217367160349509068638993220657204628569911797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (28435454073891793094914968104387632074993580231868545437441790568760574748643820854789345525075007367165888577544155752370324089116983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanH0) = N3.frac (28435454073891793094914968104387632074993580231868545437441790568760574748643820854789345525075007367165888577544155752370324089116983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28608767739 : Int) * (300600586024392916579447937590358077146553964188104531391764120753933057658635334405691285996058117358758175785726674658608721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8599812347779146338898228387365121554928406225687206245240414148122820417309993429711017600797449949062316788521188266644954015968851819 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanP6) = N3.frac (8599812347779146338898228387365121554928406225687206245240414148122820417309993429711017600797449949062316788521188266644954015968851819) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8599812347779146338898228387365121554928406225687206245240414148122820417309993429711017600797449949062316788521188266644954015968851819 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8599812347779146338898228387365121554928406225687206245240414148122820417309993429711017600797449949062316788521188266644954015968851819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanP6) / (13 : Rat)) = N3.frac (8599812347779146338898228387365121554928406225687206245240414148122820417309993429711017600797449949062316788521188266644954015968851819) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((28435454073891793094914968104387632074993580231868545437441790568760574748643820854789345525075007367165888577544155752370324089116983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8599812347779146338898228387365121554928406225687206245240414148122820417309993429711017600797449949062316788521188266644954015968851819 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanH0) - ((q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanP6) / (13 : Rat))) = N3.frac (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((28435454073891793094914968104387632074993580231868545437441790568760574748643820854789345525075007367165888577544155752370324089116983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8599812347779146338898228387365121554928406225687206245240414148122820417309993429711017600797449949062316788521188266644954015968851819 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (446892610091119168011552299544403331385795753873328416949809693407051310353771462963899250065001922461984660134746985609961703192739020468449123546186123581419 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanH0) + ((q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanP6) / (13 : Rat))) = N3.frac (446892610091119168011552299544403331385795753873328416949809693407051310353771462963899250065001922461984660134746985609961703192739020468449123546186123581419) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7152191935 : Int) * 1099511627776 - (28608767739 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G022082F04AtanUp - q11EdgeS002G022082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((446892610091119168011552299544403331385795753873328416949809693407051310353771462963899250065001922461984660134746985609961703192739020468449123546186123581419 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanH0) + ((q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G022082F04AtanUp - q11EdgeS002G022082F04AtanDown)) = N3.frac (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G022082F04AtanSeries.lo = N3.frac (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c82556967409894
  have hBridge52 : q11EdgeS002G022082F04AtanSeries.hi = N3.frac (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3afda5e8b4a45ed2
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanH0) - ((q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanP6) / (13 : Rat))) = q11EdgeS002G022082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanH0) + ((q11EdgeS002G022082F04AtanDown * q11EdgeS002G022082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G022082F04AtanUp - q11EdgeS002G022082F04AtanDown)) = q11EdgeS002G022082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fb3e989f8ab12716 : q11EdgeS002G022082F04AtanShifted.lo = N3.frac (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0cb8891293d4c2ec : q11EdgeS002G022082F04AtanShifted.hi = N3.frac (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanShifted_exact : atanS q11EdgeS002G022082F04AtanReduced = q11EdgeS002G022082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082F04AtanReduced q11EdgeS002G022082F04AtanRatio q11EdgeS002G022082F04AtanIndex q11EdgeS002G022082F04AtanSeries q11EdgeS002G022082F04AtanShifted
    q11EdgeS002G022082F04AtanIndex_exact q11EdgeS002G022082F04AtanRatio_exact q11EdgeS002G022082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F04AtanSeries.lo = N3.frac (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c82556967409894
  have hBridge5 : q11EdgeS002G022082F04AtanSeries.hi = N3.frac (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3afda5e8b4a45ed2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G022082F04AtanSeries.lo) = N3.frac (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G022082F04AtanSeries.hi) = N3.frac (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G022082F04AtanShifted.lo = N3.frac (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb3e989f8ab12716
  have hBridge17 : q11EdgeS002G022082F04AtanShifted.hi = N3.frac (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cb8891293d4c2ec
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G022082F04AtanSeries.lo) = q11EdgeS002G022082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G022082F04AtanSeries.hi) = q11EdgeS002G022082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G022082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_21145dd5fe53a694 : q11EdgeS002G022082F04AtanPositive.lo = N3.frac (506173377210111085283237883151083345400585968148787682570887166221569378179409258448721538775147828640735582686364133174983100908567775680659562842761536669182877926149468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be8742a74917deac : q11EdgeS002G022082F04AtanPositive.hi = N3.frac (506173377210409096139615469083781387142429715611385506857012670955549029407871636540150421521506585628095464819314828601355515386317389181631947130311517838639642767782170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082F04AtanPositive_exact : atanP q11EdgeS002G022082F04AtanMagnitude = q11EdgeS002G022082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082F04AtanMagnitude q11EdgeS002G022082F04AtanReduced q11EdgeS002G022082F04AtanShifted q11EdgeS002G022082F04AtanPositive
    q11EdgeS002G022082F04AtanReduced_exact q11EdgeS002G022082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F04AtanMagnitude = N3.frac (34666976731880472889589) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (1 : Int) * 902018187450000000000 < (34666976731880472889589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33764958544430472889588 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082F04AtanShifted.lo = N3.frac (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb3e989f8ab12716
  have hBridge24 : q11EdgeS002G022082F04AtanShifted.hi = N3.frac (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cb8891293d4c2ec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (446892610106743519505883840662468225520910551233600150653847874017101390936696448516692176993704054507817437450401919400224343340330737586723961414144105912299 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506173377210111085283237883151083345400585968148787682570887166221569378179409258448721538775147828640735582686364133174983100908567775680659562842761536669182877926149468673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082F04AtanShifted.hi) = N3.frac (506173377210111085283237883151083345400585968148787682570887166221569378179409258448721538775147828640735582686364133174983100908567775680659562842761536669182877926149468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (446892610091119168004930444036613388704844118015057273352514820613272161544936344069844678343673227521107176582132949149183719265577705503132508953890107680789 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506173377210409096139615469083781387142429715611385506857012670955549029407871636540150421521506585628095464819314828601355515386317389181631947130311517838639642767782170111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082F04AtanShifted.lo) = N3.frac (506173377210409096139615469083781387142429715611385506857012670955549029407871636540150421521506585628095464819314828601355515386317389181631947130311517838639642767782170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082F04AtanPositive.lo = N3.frac (506173377210111085283237883151083345400585968148787682570887166221569378179409258448721538775147828640735582686364133174983100908567775680659562842761536669182877926149468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21145dd5fe53a694
  have hBridge46 : q11EdgeS002G022082F04AtanPositive.hi = N3.frac (506173377210409096139615469083781387142429715611385506857012670955549029407871636540150421521506585628095464819314828601355515386317389181631947130311517838639642767782170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be8742a74917deac
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506173377210111085283237883151083345400585968148787682570887166221569378179409258448721538775147828640735582686364133174983100908567775680659562842761536669182877926149468673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506173377210111085283237883151083345400585968148787682570887166221569378179409258448721538775147828640735582686364133174983100908567775680659562842761536669182877926149468673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082F04AtanShifted.hi) = q11EdgeS002G022082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506173377210409096139615469083781387142429715611385506857012670955549029407871636540150421521506585628095464819314828601355515386317389181631947130311517838639642767782170111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506173377210409096139615469083781387142429715611385506857012670955549029407871636540150421521506585628095464819314828601355515386317389181631947130311517838639642767782170111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082F04AtanShifted.lo) = q11EdgeS002G022082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082F04AtanValue_exact : atanI q11EdgeS002G022082F04AtanArgument = q11EdgeS002G022082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082F04AtanArgument q11EdgeS002G022082F04AtanMagnitude q11EdgeS002G022082F04AtanPositive q11EdgeS002G022082F04AtanValue
    q11EdgeS002G022082F04AtanMagnitude_exact q11EdgeS002G022082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F04AtanArgument = N3.frac (34666976731880472889589) (902018187450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (902018187450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902018187449999999999 rfl
  have hInt7 : (0 : Int) * 902018187450000000000 ≤ (34666976731880472889589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34666976731880472889589 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082F04AtanPositive.lo = N3.frac (506173377210111085283237883151083345400585968148787682570887166221569378179409258448721538775147828640735582686364133174983100908567775680659562842761536669182877926149468673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21145dd5fe53a694
  have hBridge10 : q11EdgeS002G022082F04AtanPositive.hi = N3.frac (506173377210409096139615469083781387142429715611385506857012670955549029407871636540150421521506585628095464819314828601355515386317389181631947130311517838639642767782170111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be8742a74917deac
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1698506512011 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506173377210111085283237883151083345400585968148787682570887166221569378179409258448721538775147828640735582686364133174983100908567775680659562842761536669182877926149468673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53488399285052480311021637363911624280036992371435660147881606763902136953153840226338960560935757617972908434229908260477674912465350923010598954866210808901416527748661248 rfl
  have hInt13 : (506173377210111085283237883151083345400585968148787682570887166221569378179409258448721538775147828640735582686364133174983100908567775680659562842761536669182877926149468673 : Int) * 1099511627776 < ((1698506512011 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 274178000565351320877298651288531050856848876437475125279395859182520856066954082717476375680887248512830848646938854847544972467777776921627586656830326791098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G022082F04AtanPositive.lo) = N3.frac (1698506512011) 1099511627776 := root129_rdn_cert (1698506512011 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1698506512013 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506173377210409096139615469083781387142429715611385506857012670955549029407871636540150421521506585628095464819314828601355515386317389181631947130311517838639642767782170111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53488401225287938864844407773682093191954582036403757008164321484906540815976939472481856363190612207287125554992946366281501341234629906258259930725277887319828135344603135 rfl
  have hInt17 : (506173377210409096139615469083781387142429715611385506857012670955549029407871636540150421521506585628095464819314828601355515386317389181631947130311517838639642767782170111 : Int) * 1099511627776 ≤ (1698506512013 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 274177998625115862323475880878760581944931286772507028419113144461516452204130983471333479878632393923516631526175816741741146039008497938379925680971259712680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G022082F04AtanPositive.hi) = N3.frac (1698506512013) 1099511627776 := root129_rup_cert (1698506512013 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082F04AtanValue.lo = N3.frac (1698506512011) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G022082F04AtanValue.hi = N3.frac (1698506512013) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698506512011 : Int) * 1099511627776 = (1698506512011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082F04AtanPositive.lo) = q11EdgeS002G022082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698506512013 : Int) * 1099511627776 = (1698506512013 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082F04AtanPositive.hi) = q11EdgeS002G022082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082F04 : EV := ⟨⟨((7354309545547 : Rat) / 1099511627776), ((3677154772903 : Rat) / 549755813888)⟩, ⟨((4245216818013 : Rat) / 2199023255552), ((530652102261 : Rat) / 274877906944)⟩, ⟨((1698506512011 : Rat) / 1099511627776), ((1698506512013 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G022082F04AtU_exact : edge q11EdgeS002G022082F04U q11EdgeS002G022082Y = q11EdgeS002G022082F04 := by
  refine q11Edge082_exact q11EdgeS002G022082F04U q11EdgeS002G022082Y q11EdgeS002G022082F04LogArgument q11EdgeS002G022082F04AtanArgument q11EdgeS002G022082F04LogValue q11EdgeS002G022082F04AtanValue q11EdgeS002G022082F04
    q11EdgeS002G022082F04LogArgument_exact q11EdgeS002G022082F04AtanArgument_exact q11EdgeS002G022082F04LogValue_exact q11EdgeS002G022082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082F04U = N3.frac (34666976731880472889589) (5031030560458060805000) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (5031030560458060805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031030560458060804999 rfl
  have hInt18 : (0 : Int) * 5031030560458060805000 ≤ (34666976731880472889589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34666976731880472889589 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082F04LogValue.lo = N3.frac (4245216818013) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G022082F04LogValue.hi = N3.frac (530652102261) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4245216818013 : Int) * (2199023255552 : Int) = (4245216818013 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.lo) = N3.frac (4245216818013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (530652102261 : Int) * (274877906944 : Int) = (530652102261 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.hi) = N3.frac (530652102261) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082F04AtanValue.lo = N3.frac (1698506512011) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G022082F04AtanValue.hi = N3.frac (1698506512013) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4245216818013 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046193562461 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.lo) - (1 : Rat)) = N3.frac (2046193562461) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34666976731880472889589 : Int) * (2046193562461 : Int) * (11063353201840088031771869839360000 : Int) = (70935344618759100053589446628118529 : Int) * 5031030560458060805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.lo) - (1 : Rat))) = N3.frac (70935344618759100053589446628118529) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (1698506512011 : Int) * (8643244688937568774821773312 : Int) = (2393880883337787303846796875 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082F04AtanValue.lo) = N3.frac (2393880883337787303846796875) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11063353201840088031771869839360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70935344618759100053589446628118529 : Int) * 8643244688937568774821773312 + (2393880883337787303846796875 : Int) * 11063353201840088031771869839360000) * (11063353201840088031771869839360000 : Int) = (73999512149431467802513346628118529 : Int) * 11063353201840088031771869839360000 * 8643244688937568774821773312 := rfl
  have hBridge57 : ((q11EdgeS002G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F04AtanValue.lo)) = N3.frac (73999512149431467802513346628118529) (11063353201840088031771869839360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((530652102261 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255774195317 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.hi) - (1 : Rat)) = N3.frac (255774195317) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1382919150230011003971483729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34666976731880472889589 : Int) * (255774195317 : Int) * (1382919150230011003971483729920000 : Int) = (8866918077669890413560060261854713 : Int) * 5031030560458060805000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.hi) - (1 : Rat))) = N3.frac (8866918077669890413560060261854713) (1382919150230011003971483729920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (1698506512013 : Int) * (8643244688937568774821773312 : Int) = (2393880883340606110682578125 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082F04AtanValue.hi) = N3.frac (2393880883340606110682578125) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1382919150230011003971483729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1382919150230011003971483729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8866918077669890413560060261854713 : Int) * 8643244688937568774821773312 + (2393880883340606110682578125 : Int) * 1382919150230011003971483729920000) * (1382919150230011003971483729920000 : Int) = (9249939019004387391269272761854713 : Int) * 1382919150230011003971483729920000 * 8643244688937568774821773312 := rfl
  have hBridge77 : ((q11EdgeS002G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F04AtanValue.hi)) = N3.frac (9249939019004387391269272761854713) (1382919150230011003971483729920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11063353201840088031771869839360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7354309545547 : Int) * 11063353201840088031771869839360000 ≤ (73999512149431467802513346628118529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 756539391729679565847259726741504 rfl
  have hInt80 : (73999512149431467802513346628118529 : Int) * 1099511627776 < ((7354309545547 : Int)+1) * 11063353201840088031771869839360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10306813810110408465924610112618495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F04AtanValue.lo))) = N3.frac (7354309545547) 1099511627776 := root129_rdn_cert (7354309545547 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1382919150230011003971483729920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7354309545806 : Int)-1) * 1382919150230011003971483729920000 < (9249939019004387391269272761854713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1141791562493744158712202461708287 rfl
  have hInt84 : (9249939019004387391269272761854713 : Int) * 1099511627776 ≤ (7354309545806 : Int) * 1382919150230011003971483729920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241127587736266845259281268211712 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F04AtanValue.hi))) = N3.frac (7354309545806) 1099511627776 := root129_rup_cert (7354309545806 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082F04.g.lo = N3.frac (7354309545547) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7354309545547 : Int) * 1099511627776 = (7354309545547 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F04AtanValue.lo))) = q11EdgeS002G022082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082F04.g.hi = N3.frac (3677154772903) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7354309545806 : Int) * 549755813888 = (3677154772903 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082F04AtanValue.hi))) = q11EdgeS002G022082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082F04.l.lo = N3.frac (4245216818013) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4245216818013 : Int) * 2199023255552 = (4245216818013 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.lo) = q11EdgeS002G022082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082F04.l.hi = N3.frac (530652102261) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (530652102261 : Int) * 274877906944 = (530652102261 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082F04LogValue.hi) = q11EdgeS002G022082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082F04.a.lo = N3.frac (1698506512011) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1698506512011 : Int) * 1099511627776 = (1698506512011 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G022082F04AtanValue.lo = q11EdgeS002G022082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082F04.a.hi = N3.frac (1698506512013) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1698506512013 : Int) * 1099511627776 = (1698506512013 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G022082F04AtanValue.hi = q11EdgeS002G022082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082F04_exact : edge (q11EdgeS002G022082X + frequencyEdge 4) q11EdgeS002G022082Y = q11EdgeS002G022082F04 := by
  rw [q11EdgeS002G022082F04U_exact]
  exact q11EdgeS002G022082F04AtU_exact

end Li2Lean.P0.Q11Data
end
