/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G001.Coordinates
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
def q11EdgeS003G001082E0U : Rat := ((12025440181895960822161 : Rat) / 5043673888841805445000)
def q11EdgeS003G001082E0LogArgument : Rat := ((145756362770734518975258615097129415068709921 : Rat) / 25438646296984620828154076727231648025000000)
def q11EdgeS003G001082E0AtanArgument : Rat := ((12025440181895960822161 : Rat) / 1070117377850000000000)
theorem q11EdgeS003G001082E0U_exact : q11EdgeS003G001082X = q11EdgeS003G001082E0U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082E0U = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12025440181895960822161 : Int) * 5043673888841805445000 = (12025440181895960822161 : Int) * 5043673888841805445000 := rfl
  have hBridge6 : q11EdgeS003G001082X = q11EdgeS003G001082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G001082E0LogArgument_exact : q11EdgeS003G001082E0U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082E0LogArgument := by
  have hBridge1 : q11EdgeS003G001082E0U = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hInt2 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12025440181895960822161 : Int) * (12025440181895960822161 : Int) * (25438646296984620828154076727231648025000000 : Int) = (144611211568357959304636115097129415068709921 : Int) * 5043673888841805445000 * 5043673888841805445000 := rfl
  have hBridge6 : (q11EdgeS003G001082E0U * q11EdgeS003G001082E0U) = N3.frac (144611211568357959304636115097129415068709921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0U ^ 2) = (q11EdgeS003G001082E0U * q11EdgeS003G001082E0U) := pow_two q11EdgeS003G001082E0U
  have hBridge8 : (q11EdgeS003G001082E0U ^ 2) = N3.frac (144611211568357959304636115097129415068709921) (25438646296984620828154076727231648025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt10 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214023475570000000 : Int) * (214023475570000000 : Int) * (1017545851879384833126163069089265921 : Int) = (45806048095062386824900000000000000 : Int) * 1008734777768361089 * 1008734777768361089 := rfl
  have hBridge14 : (q11EdgeS003G001082Y * q11EdgeS003G001082Y) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G001082Y ^ 2) = (q11EdgeS003G001082Y * q11EdgeS003G001082Y) := pow_two q11EdgeS003G001082Y
  have hBridge16 : (q11EdgeS003G001082Y ^ 2) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := hBridge15.trans hBridge14
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144611211568357959304636115097129415068709921 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 25438646296984620828154076727231648025000000) * (25438646296984620828154076727231648025000000 : Int) = (145756362770734518975258615097129415068709921 : Int) * 25438646296984620828154076727231648025000000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082E0U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (145756362770734518975258615097129415068709921) (25438646296984620828154076727231648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082E0LogArgument = N3.frac (145756362770734518975258615097129415068709921) (25438646296984620828154076727231648025000000) := rfl
  have hInt23 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145756362770734518975258615097129415068709921 : Int) * 25438646296984620828154076727231648025000000 = (145756362770734518975258615097129415068709921 : Int) * 25438646296984620828154076727231648025000000 := rfl
  have hBridge26 : ((q11EdgeS003G001082E0U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082E0AtanArgument_exact : q11EdgeS003G001082E0U / q11EdgeS003G001082Y = q11EdgeS003G001082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G001082E0U = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12025440181895960822161 : Int) * 1008734777768361089 * (1070117377850000000000 : Int) = (12025440181895960822161 : Int) * 5043673888841805445000 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082E0U / q11EdgeS003G001082Y) = N3.frac (12025440181895960822161) (1070117377850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082E0AtanArgument = N3.frac (12025440181895960822161) (1070117377850000000000) := rfl
  have hInt10 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12025440181895960822161 : Int) * 1070117377850000000000 = (12025440181895960822161 : Int) * 1070117377850000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082E0U / q11EdgeS003G001082Y) = q11EdgeS003G001082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082E0LogK : Int := 3
def q11EdgeS003G001082E0LogDown : Rat := ((393743474539 : Rat) / 549755813888)
def q11EdgeS003G001082E0LogUp : Rat := ((787486949079 : Rat) / 1099511627776)
def q11EdgeS003G001082E0LogY : Rat := ((-156012339349 : Rat) / 943499288427)
theorem q11EdgeS003G001082E0LogK_exact : logRed q11EdgeS003G001082E0LogArgument = q11EdgeS003G001082E0LogK := by
  have hBridge1 : q11EdgeS003G001082E0LogArgument = N3.frac (145756362770734518975258615097129415068709921) (25438646296984620828154076727231648025000000) := rfl
  have hInt2 : (25438646296984620828154076727231648025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4860909686992798781293382042278839807968481 : Int) * 145756362770734518975258615097129415068709921 + (-27851659536501487267175737047052087932653780 : Int) * 25438646296984620828154076727231648025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082E0LogArgument.num = (145756362770734518975258615097129415068709921 : Int) ∧ q11EdgeS003G001082E0LogArgument.den = (25438646296984620828154076727231648025000000 : Nat) := N3.canonical hInt2 (4860909686992798781293382042278839807968481) (-27851659536501487267175737047052087932653780) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145756362770734518975258615097129415068709921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145756362770734518975258615097129415068709921 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145756362770734518975258615097129415068709921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25438646296984620828154076727231648025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25438646296984620828154076727231648025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25438646296984620828154076727231648025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101754585187938483312616306908926592100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145756362770734518975258615097129415068709921 : Int) * 1 * (101754585187938483312616306908926592100000000 : Int) = (145756362770734518975258615097129415068709921 : Int) * 25438646296984620828154076727231648025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082E0LogArgument / pow2z (2 : Int)) = N3.frac (145756362770734518975258615097129415068709921) (101754585187938483312616306908926592100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101754585187938483312616306908926592100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101754585187938483312616306908926592099999999 rfl
  have hInt41 : (4 : Int) * 101754585187938483312616306908926592100000000 < (145756362770734518975258615097129415068709921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30250747560449623675310617655681876806129762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G001082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G001082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145756362770734518975258615097129415068709921 : Int) - (Nat.log2 25438646296984620828154076727231648025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G001082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G001082E0LogDown_exact : rdn (q11EdgeS003G001082E0LogArgument / pow2z q11EdgeS003G001082E0LogK) = q11EdgeS003G001082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G001082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G001082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E0LogArgument = N3.frac (145756362770734518975258615097129415068709921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203509170375876966625232613817853184200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145756362770734518975258615097129415068709921 : Int) * 1 * (203509170375876966625232613817853184200000000 : Int) = (145756362770734518975258615097129415068709921 : Int) * 25438646296984620828154076727231648025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E0LogArgument / pow2z q11EdgeS003G001082E0LogK) = N3.frac (145756362770734518975258615097129415068709921) (203509170375876966625232613817853184200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203509170375876966625232613817853184200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (787486949078 : Int) * 203509170375876966625232613817853184200000000 ≤ (145756362770734518975258615097129415068709921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65225517241298488527621873742433955470365696 rfl
  have hInt18 : (145756362770734518975258615097129415068709921 : Int) * 1099511627776 < ((787486949078 : Int)+1) * 203509170375876966625232613817853184200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138283653134578478097610740075419228729634303 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082E0LogArgument / pow2z q11EdgeS003G001082E0LogK)) = N3.frac (787486949078) 1099511627776 := root129_rdn_cert (787486949078 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082E0LogDown = N3.frac (393743474539) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787486949078 : Int) * 549755813888 = (393743474539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082E0LogArgument / pow2z q11EdgeS003G001082E0LogK)) = q11EdgeS003G001082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082E0LogUp_exact : rup (q11EdgeS003G001082E0LogArgument / pow2z q11EdgeS003G001082E0LogK) = q11EdgeS003G001082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G001082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G001082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E0LogArgument = N3.frac (145756362770734518975258615097129415068709921) (25438646296984620828154076727231648025000000) := rfl
  have hInt10 : (25438646296984620828154076727231648025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203509170375876966625232613817853184200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145756362770734518975258615097129415068709921 : Int) * 1 * (203509170375876966625232613817853184200000000 : Int) = (145756362770734518975258615097129415068709921 : Int) * 25438646296984620828154076727231648025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E0LogArgument / pow2z q11EdgeS003G001082E0LogK) = N3.frac (145756362770734518975258615097129415068709921) (203509170375876966625232613817853184200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203509170375876966625232613817853184200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((787486949079 : Int)-1) * 203509170375876966625232613817853184200000000 < (145756362770734518975258615097129415068709921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65225517241298488527621873742433955470365695 rfl
  have hInt18 : (145756362770734518975258615097129415068709921 : Int) * 1099511627776 ≤ (787486949079 : Int) * 203509170375876966625232613817853184200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138283653134578478097610740075419228729634304 rfl
  have hBridge19 : (rup (q11EdgeS003G001082E0LogArgument / pow2z q11EdgeS003G001082E0LogK)) = N3.frac (787486949079) 1099511627776 := root129_rup_cert (787486949079 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082E0LogUp = N3.frac (787486949079) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787486949079 : Int) * 1099511627776 = (787486949079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082E0LogArgument / pow2z q11EdgeS003G001082E0LogK)) = q11EdgeS003G001082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082E0LogY_exact : logCoordinate q11EdgeS003G001082E0LogDown = q11EdgeS003G001082E0LogY := by
  have hBridge1 : q11EdgeS003G001082E0LogDown = N3.frac (393743474539) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((393743474539 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-156012339349 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082E0LogDown - (1 : Rat)) = N3.frac (-156012339349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((393743474539 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (943499288427 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082E0LogDown + (1 : Rat)) = N3.frac (943499288427) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-156012339349 : Int) * 549755813888 * (943499288427 : Int) = (-156012339349 : Int) * 549755813888 * (943499288427 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082E0LogDown - (1 : Rat)) / (q11EdgeS003G001082E0LogDown + (1 : Rat))) = N3.frac (-156012339349) (943499288427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082E0LogDown = ((q11EdgeS003G001082E0LogDown - (1 : Rat)) / (q11EdgeS003G001082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082E0LogDown = N3.frac (-156012339349) (943499288427) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt23 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-156012339349 : Int) * 943499288427 = (-156012339349 : Int) * 943499288427 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082E0LogDown = q11EdgeS003G001082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082E0LogH0 : Rat := ((72403764069606616573875278401279101048790664804347091499405649712353028689337971386726521881229926710216756759604483146596 : Rat) / 71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955)
def q11EdgeS003G001082E0LogH1 : Rat := ((27312260258919306547912435496935986178066378353743760724662085654115516731305886491296520517270841 : Rat) / 80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395)
def q11EdgeS003G001082E0LogH2 : Rat := ((18467149682667549891223341313676000102806573294326718815258963893286668576 : Rat) / 90529252947975009009651251821992742285313123680750674976314992149556638755)
def q11EdgeS003G001082E0LogH3 : Rat := ((2968786517911031195741343360984030289692411541165 : Rat) / 20339289518558196857101053033275887845313061859519)
def q11EdgeS003G001082E0LogH4 : Rat := ((370783652968412463006364 : Rat) / 3264033326628269565825873)
def q11EdgeS003G001082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082E0LogP1 : Rat := ((24339850029147533743801 : Rat) / 890190907262255336134329)
def q11EdgeS003G001082E0LogP2 : Rat := ((592428299441393199237688263046017939105927601 : Rat) / 792439851372397280146794274023735890077132280241)
def q11EdgeS003G001082E0LogP3 : Rat := ((14419615961426418109216098062864416212185668059773054370686388551401 : Rat) / 705422750243961109166113650560982407418024340369485779036220718048493289)
def q11EdgeS003G001082E0LogP4 : Rat := ((350971289979021045623931465070515499413786934051699582363544257690450986773689334653615201 : Rat) / 627960918043107091523341559530774855145726526015298332409688555597637986712448487635176159018081)
def q11EdgeS003G001082E0LogP5 : Rat := ((8542588562625822915098529962800467402413707403867594374506185318162748760003088688352603776881043445142773119001 : Rat) / 559005099358032268541912309480744187749714223694320812964493254714432857947082752395247576725633216687488840994955802649)
def q11EdgeS003G001082E0LogP6 : Rat := ((207925324475023524268605610054709266920056357042254937525617390081937539023500542898868921123459669006178219040146154588234363219062801 : Rat) / 497621256561753933101537219168094926934271484889835608877004237260053766876090340981669371639337660396231157706794265740822709493874603078037521)
theorem q11EdgeS003G001082E0LogH6_exact : hsum (q11EdgeS003G001082E0LogY ^ 2) 6 0 = q11EdgeS003G001082E0LogH6 := by
  have hBridge1 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt2 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge6 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge8 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082E0LogH5_exact : hsum (q11EdgeS003G001082E0LogY ^ 2) 5 1 = q11EdgeS003G001082E0LogH5 := by
  have hBridge1 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt2 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge6 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge8 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24339850029147533743801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 890190907262255336134329 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH6)) = q11EdgeS003G001082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082E0LogY ^ 2) 5 0 q11EdgeS003G001082E0LogH6 q11EdgeS003G001082E0LogH5 q11EdgeS003G001082E0LogH6_exact hBridge32
theorem q11EdgeS003G001082E0LogH4_exact : hsum (q11EdgeS003G001082E0LogY ^ 2) 4 2 = q11EdgeS003G001082E0LogH4 := by
  have hBridge1 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt2 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge6 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge8 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E0LogH4 = N3.frac (370783652968412463006364) (3264033326628269565825873) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9792099979884808697477619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24339850029147533743801 : Int) * (1 : Int) * (9792099979884808697477619 : Int) = (24339850029147533743801 : Int) * 890190907262255336134329 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH5) = N3.frac (24339850029147533743801) (9792099979884808697477619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9792099979884808697477619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3264033326628269565825873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9792099979884808697477619 + (24339850029147533743801 : Int) * 9) * (3264033326628269565825873 : Int) = (370783652968412463006364 : Int) * 9 * 9792099979884808697477619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH5)) = N3.frac (370783652968412463006364) (3264033326628269565825873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3264033326628269565825873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3264033326628269565825873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (370783652968412463006364 : Int) * 3264033326628269565825873 = (370783652968412463006364 : Int) * 3264033326628269565825873 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH5)) = q11EdgeS003G001082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082E0LogY ^ 2) 4 1 q11EdgeS003G001082E0LogH5 q11EdgeS003G001082E0LogH4 q11EdgeS003G001082E0LogH5_exact hBridge32
theorem q11EdgeS003G001082E0LogH3_exact : hsum (q11EdgeS003G001082E0LogY ^ 2) 3 3 = q11EdgeS003G001082E0LogH3 := by
  have hBridge1 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt2 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge6 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge8 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E0LogH3 = N3.frac (2968786517911031195741343360984030289692411541165) (20339289518558196857101053033275887845313061859519) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082E0LogH4 = N3.frac (370783652968412463006364) (3264033326628269565825873) := rfl
  have hInt19 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3264033326628269565825873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2905612788365456693871579004753698263616151694217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24339850029147533743801 : Int) * (370783652968412463006364 : Int) * (2905612788365456693871579004753698263616151694217 : Int) = (9024818506510643124252050890047432296608549564 : Int) * 890190907262255336134329 * 3264033326628269565825873 := rfl
  have hBridge23 : ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH4) = N3.frac (9024818506510643124252050890047432296608549564) (2905612788365456693871579004753698263616151694217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2905612788365456693871579004753698263616151694217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20339289518558196857101053033275887845313061859519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2905612788365456693871579004753698263616151694217 + (9024818506510643124252050890047432296608549564 : Int) * 7) * (20339289518558196857101053033275887845313061859519 : Int) = (2968786517911031195741343360984030289692411541165 : Int) * 7 * 2905612788365456693871579004753698263616151694217 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH4)) = N3.frac (2968786517911031195741343360984030289692411541165) (20339289518558196857101053033275887845313061859519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20339289518558196857101053033275887845313061859519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20339289518558196857101053033275887845313061859519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2968786517911031195741343360984030289692411541165 : Int) * 20339289518558196857101053033275887845313061859519 = (2968786517911031195741343360984030289692411541165 : Int) * 20339289518558196857101053033275887845313061859519 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH4)) = q11EdgeS003G001082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082E0LogY ^ 2) 3 2 q11EdgeS003G001082E0LogH4 q11EdgeS003G001082E0LogH3 q11EdgeS003G001082E0LogH4_exact hBridge32
theorem q11EdgeS003G001082E0LogH2_exact : hsum (q11EdgeS003G001082E0LogY ^ 2) 2 4 = q11EdgeS003G001082E0LogH2 := by
  have hBridge1 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt2 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge6 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge8 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E0LogH2 = N3.frac (18467149682667549891223341313676000102806573294326718815258963893286668576) (90529252947975009009651251821992742285313123680750674976314992149556638755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082E0LogH3 = N3.frac (2968786517911031195741343360984030289692411541165) (20339289518558196857101053033275887845313061859519) := rfl
  have hInt19 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20339289518558196857101053033275887845313061859519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18105850589595001801930250364398548457062624736150134995262998429911327751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24339850029147533743801 : Int) * (2968786517911031195741343360984030289692411541165 : Int) * (18105850589595001801930250364398548457062624736150134995262998429911327751 : Int) = (72259818614509617858618189855490329148789711635316763999193092675068165 : Int) * 890190907262255336134329 * 20339289518558196857101053033275887845313061859519 := rfl
  have hBridge23 : ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH3) = N3.frac (72259818614509617858618189855490329148789711635316763999193092675068165) (18105850589595001801930250364398548457062624736150134995262998429911327751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18105850589595001801930250364398548457062624736150134995262998429911327751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90529252947975009009651251821992742285313123680750674976314992149556638755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18105850589595001801930250364398548457062624736150134995262998429911327751 + (72259818614509617858618189855490329148789711635316763999193092675068165 : Int) * 5) * (90529252947975009009651251821992742285313123680750674976314992149556638755 : Int) = (18467149682667549891223341313676000102806573294326718815258963893286668576 : Int) * 5 * 18105850589595001801930250364398548457062624736150134995262998429911327751 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH3)) = N3.frac (18467149682667549891223341313676000102806573294326718815258963893286668576) (90529252947975009009651251821992742285313123680750674976314992149556638755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90529252947975009009651251821992742285313123680750674976314992149556638755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90529252947975009009651251821992742285313123680750674976314992149556638755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18467149682667549891223341313676000102806573294326718815258963893286668576 : Int) * 90529252947975009009651251821992742285313123680750674976314992149556638755 = (18467149682667549891223341313676000102806573294326718815258963893286668576 : Int) * 90529252947975009009651251821992742285313123680750674976314992149556638755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH3)) = q11EdgeS003G001082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082E0LogY ^ 2) 2 3 q11EdgeS003G001082E0LogH3 q11EdgeS003G001082E0LogH2 q11EdgeS003G001082E0LogH3_exact hBridge32
theorem q11EdgeS003G001082E0LogH1_exact : hsum (q11EdgeS003G001082E0LogY ^ 2) 1 5 = q11EdgeS003G001082E0LogH1 := by
  have hBridge1 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt2 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge6 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge8 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E0LogH1 = N3.frac (27312260258919306547912435496935986178066378353743760724662085654115516731305886491296520517270841) (80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082E0LogH2 = N3.frac (18467149682667549891223341313676000102806573294326718815258963893286668576) (90529252947975009009651251821992742285313123680750674976314992149556638755) := rfl
  have hInt19 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90529252947975009009651251821992742285313123680750674976314992149556638755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24339850029147533743801 : Int) * (18467149682667549891223341313676000102806573294326718815258963893286668576 : Int) * (80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 : Int) = (449487653741947632747268783675061819054743629755998727136519664661002855273367853569540381497376 : Int) * 890190907262255336134329 * 90529252947975009009651251821992742285313123680750674976314992149556638755 := rfl
  have hBridge23 : ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH2) = N3.frac (449487653741947632747268783675061819054743629755998727136519664661002855273367853569540381497376) (80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 + (449487653741947632747268783675061819054743629755998727136519664661002855273367853569540381497376 : Int) * 3) * (80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 : Int) = (27312260258919306547912435496935986178066378353743760724662085654115516731305886491296520517270841 : Int) * 3 * 80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH2)) = N3.frac (27312260258919306547912435496935986178066378353743760724662085654115516731305886491296520517270841) (80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27312260258919306547912435496935986178066378353743760724662085654115516731305886491296520517270841 : Int) * 80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 = (27312260258919306547912435496935986178066378353743760724662085654115516731305886491296520517270841 : Int) * 80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH2)) = q11EdgeS003G001082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082E0LogY ^ 2) 1 4 q11EdgeS003G001082E0LogH2 q11EdgeS003G001082E0LogH1 q11EdgeS003G001082E0LogH2_exact hBridge32
theorem q11EdgeS003G001082E0LogH0_exact : hsum (q11EdgeS003G001082E0LogY ^ 2) 0 6 = q11EdgeS003G001082E0LogH0 := by
  have hBridge1 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt2 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge6 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge8 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082E0LogH0 = N3.frac (72403764069606616573875278401279101048790664804347091499405649712353028689337971386726521881229926710216756759604483146596) (71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082E0LogH1 = N3.frac (27312260258919306547912435496935986178066378353743760724662085654115516731305886491296520517270841) (80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395) := rfl
  have hInt19 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24339850029147533743801 : Int) * (27312260258919306547912435496935986178066378353743760724662085654115516731305886491296520517270841 : Int) * (71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 : Int) = (664776318659142110996532017916930287577339430242587168962348690667478586129018162669749534773663901989022165251821806641 : Int) * 890190907262255336134329 * 80588317815532076745495500139782773077034904171963285992576697968363541628097555913180940407320395 := rfl
  have hBridge23 : ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH1) = N3.frac (664776318659142110996532017916930287577339430242587168962348690667478586129018162669749534773663901989022165251821806641) (71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 + (664776318659142110996532017916930287577339430242587168962348690667478586129018162669749534773663901989022165251821806641 : Int) * 1) * (71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 : Int) = (72403764069606616573875278401279101048790664804347091499405649712353028689337971386726521881229926710216756759604483146596 : Int) * 1 * 71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH1)) = N3.frac (72403764069606616573875278401279101048790664804347091499405649712353028689337971386726521881229926710216756759604483146596) (71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72403764069606616573875278401279101048790664804347091499405649712353028689337971386726521881229926710216756759604483146596 : Int) * 71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 = (72403764069606616573875278401279101048790664804347091499405649712353028689337971386726521881229926710216756759604483146596 : Int) * 71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082E0LogY ^ 2) * q11EdgeS003G001082E0LogH1)) = q11EdgeS003G001082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082E0LogY ^ 2) 0 5 q11EdgeS003G001082E0LogH1 q11EdgeS003G001082E0LogH0 q11EdgeS003G001082E0LogH1_exact hBridge32
theorem q11EdgeS003G001082E0LogP0_exact : (q11EdgeS003G001082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082E0LogP0 := by
  have hBridge1 : q11EdgeS003G001082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082E0LogP1_exact : (q11EdgeS003G001082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082E0LogP1 := by
  have hBridge1 : q11EdgeS003G001082E0LogP1 = N3.frac (24339850029147533743801) (890190907262255336134329) := rfl
  have hBridge2 : q11EdgeS003G001082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt4 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge8 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge10 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24339850029147533743801 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 1 * 890190907262255336134329 := rfl
  have hBridge15 : (q11EdgeS003G001082E0LogP0 * (q11EdgeS003G001082E0LogY ^ 2)) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24339850029147533743801 : Int) * 890190907262255336134329 = (24339850029147533743801 : Int) * 890190907262255336134329 := rfl
  have hBridge19 : (q11EdgeS003G001082E0LogP0 * (q11EdgeS003G001082E0LogY ^ 2)) = q11EdgeS003G001082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E0LogY ^ 2) 0 q11EdgeS003G001082E0LogP0 q11EdgeS003G001082E0LogP1 q11EdgeS003G001082E0LogP0_exact hBridge19
theorem q11EdgeS003G001082E0LogP2_exact : (q11EdgeS003G001082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082E0LogP2 := by
  have hBridge1 : q11EdgeS003G001082E0LogP2 = N3.frac (592428299441393199237688263046017939105927601) (792439851372397280146794274023735890077132280241) := rfl
  have hBridge2 : q11EdgeS003G001082E0LogP1 = N3.frac (24339850029147533743801) (890190907262255336134329) := rfl
  have hBridge3 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt4 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge8 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge10 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge9.trans hBridge8
  have hInt11 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792439851372397280146794274023735890077132280241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24339850029147533743801 : Int) * (24339850029147533743801 : Int) * (792439851372397280146794274023735890077132280241 : Int) = (592428299441393199237688263046017939105927601 : Int) * 890190907262255336134329 * 890190907262255336134329 := rfl
  have hBridge15 : (q11EdgeS003G001082E0LogP1 * (q11EdgeS003G001082E0LogY ^ 2)) = N3.frac (592428299441393199237688263046017939105927601) (792439851372397280146794274023735890077132280241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (792439851372397280146794274023735890077132280241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (792439851372397280146794274023735890077132280241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (592428299441393199237688263046017939105927601 : Int) * 792439851372397280146794274023735890077132280241 = (592428299441393199237688263046017939105927601 : Int) * 792439851372397280146794274023735890077132280241 := rfl
  have hBridge19 : (q11EdgeS003G001082E0LogP1 * (q11EdgeS003G001082E0LogY ^ 2)) = q11EdgeS003G001082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E0LogY ^ 2) 1 q11EdgeS003G001082E0LogP1 q11EdgeS003G001082E0LogP2 q11EdgeS003G001082E0LogP1_exact hBridge19
theorem q11EdgeS003G001082E0LogP3_exact : (q11EdgeS003G001082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082E0LogP3 := by
  have hBridge1 : q11EdgeS003G001082E0LogP3 = N3.frac (14419615961426418109216098062864416212185668059773054370686388551401) (705422750243961109166113650560982407418024340369485779036220718048493289) := rfl
  have hBridge2 : q11EdgeS003G001082E0LogP2 = N3.frac (592428299441393199237688263046017939105927601) (792439851372397280146794274023735890077132280241) := rfl
  have hBridge3 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt4 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge8 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge10 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge9.trans hBridge8
  have hInt11 : (792439851372397280146794274023735890077132280241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (705422750243961109166113650560982407418024340369485779036220718048493289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (592428299441393199237688263046017939105927601 : Int) * (24339850029147533743801 : Int) * (705422750243961109166113650560982407418024340369485779036220718048493289 : Int) = (14419615961426418109216098062864416212185668059773054370686388551401 : Int) * 792439851372397280146794274023735890077132280241 * 890190907262255336134329 := rfl
  have hBridge15 : (q11EdgeS003G001082E0LogP2 * (q11EdgeS003G001082E0LogY ^ 2)) = N3.frac (14419615961426418109216098062864416212185668059773054370686388551401) (705422750243961109166113650560982407418024340369485779036220718048493289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (705422750243961109166113650560982407418024340369485779036220718048493289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (705422750243961109166113650560982407418024340369485779036220718048493289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14419615961426418109216098062864416212185668059773054370686388551401 : Int) * 705422750243961109166113650560982407418024340369485779036220718048493289 = (14419615961426418109216098062864416212185668059773054370686388551401 : Int) * 705422750243961109166113650560982407418024340369485779036220718048493289 := rfl
  have hBridge19 : (q11EdgeS003G001082E0LogP2 * (q11EdgeS003G001082E0LogY ^ 2)) = q11EdgeS003G001082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E0LogY ^ 2) 2 q11EdgeS003G001082E0LogP2 q11EdgeS003G001082E0LogP3 q11EdgeS003G001082E0LogP2_exact hBridge19
theorem q11EdgeS003G001082E0LogP4_exact : (q11EdgeS003G001082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082E0LogP4 := by
  have hBridge1 : q11EdgeS003G001082E0LogP4 = N3.frac (350971289979021045623931465070515499413786934051699582363544257690450986773689334653615201) (627960918043107091523341559530774855145726526015298332409688555597637986712448487635176159018081) := rfl
  have hBridge2 : q11EdgeS003G001082E0LogP3 = N3.frac (14419615961426418109216098062864416212185668059773054370686388551401) (705422750243961109166113650560982407418024340369485779036220718048493289) := rfl
  have hBridge3 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt4 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge8 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge10 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge9.trans hBridge8
  have hInt11 : (705422750243961109166113650560982407418024340369485779036220718048493289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (627960918043107091523341559530774855145726526015298332409688555597637986712448487635176159018081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14419615961426418109216098062864416212185668059773054370686388551401 : Int) * (24339850029147533743801 : Int) * (627960918043107091523341559530774855145726526015298332409688555597637986712448487635176159018081 : Int) = (350971289979021045623931465070515499413786934051699582363544257690450986773689334653615201 : Int) * 705422750243961109166113650560982407418024340369485779036220718048493289 * 890190907262255336134329 := rfl
  have hBridge15 : (q11EdgeS003G001082E0LogP3 * (q11EdgeS003G001082E0LogY ^ 2)) = N3.frac (350971289979021045623931465070515499413786934051699582363544257690450986773689334653615201) (627960918043107091523341559530774855145726526015298332409688555597637986712448487635176159018081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (627960918043107091523341559530774855145726526015298332409688555597637986712448487635176159018081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (627960918043107091523341559530774855145726526015298332409688555597637986712448487635176159018081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (350971289979021045623931465070515499413786934051699582363544257690450986773689334653615201 : Int) * 627960918043107091523341559530774855145726526015298332409688555597637986712448487635176159018081 = (350971289979021045623931465070515499413786934051699582363544257690450986773689334653615201 : Int) * 627960918043107091523341559530774855145726526015298332409688555597637986712448487635176159018081 := rfl
  have hBridge19 : (q11EdgeS003G001082E0LogP3 * (q11EdgeS003G001082E0LogY ^ 2)) = q11EdgeS003G001082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E0LogY ^ 2) 3 q11EdgeS003G001082E0LogP3 q11EdgeS003G001082E0LogP4 q11EdgeS003G001082E0LogP3_exact hBridge19
theorem q11EdgeS003G001082E0LogP5_exact : (q11EdgeS003G001082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082E0LogP5 := by
  have hBridge1 : q11EdgeS003G001082E0LogP5 = N3.frac (8542588562625822915098529962800467402413707403867594374506185318162748760003088688352603776881043445142773119001) (559005099358032268541912309480744187749714223694320812964493254714432857947082752395247576725633216687488840994955802649) := rfl
  have hBridge2 : q11EdgeS003G001082E0LogP4 = N3.frac (350971289979021045623931465070515499413786934051699582363544257690450986773689334653615201) (627960918043107091523341559530774855145726526015298332409688555597637986712448487635176159018081) := rfl
  have hBridge3 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt4 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge8 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge10 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge9.trans hBridge8
  have hInt11 : (627960918043107091523341559530774855145726526015298332409688555597637986712448487635176159018081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (559005099358032268541912309480744187749714223694320812964493254714432857947082752395247576725633216687488840994955802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (350971289979021045623931465070515499413786934051699582363544257690450986773689334653615201 : Int) * (24339850029147533743801 : Int) * (559005099358032268541912309480744187749714223694320812964493254714432857947082752395247576725633216687488840994955802649 : Int) = (8542588562625822915098529962800467402413707403867594374506185318162748760003088688352603776881043445142773119001 : Int) * 627960918043107091523341559530774855145726526015298332409688555597637986712448487635176159018081 * 890190907262255336134329 := rfl
  have hBridge15 : (q11EdgeS003G001082E0LogP4 * (q11EdgeS003G001082E0LogY ^ 2)) = N3.frac (8542588562625822915098529962800467402413707403867594374506185318162748760003088688352603776881043445142773119001) (559005099358032268541912309480744187749714223694320812964493254714432857947082752395247576725633216687488840994955802649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (559005099358032268541912309480744187749714223694320812964493254714432857947082752395247576725633216687488840994955802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (559005099358032268541912309480744187749714223694320812964493254714432857947082752395247576725633216687488840994955802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8542588562625822915098529962800467402413707403867594374506185318162748760003088688352603776881043445142773119001 : Int) * 559005099358032268541912309480744187749714223694320812964493254714432857947082752395247576725633216687488840994955802649 = (8542588562625822915098529962800467402413707403867594374506185318162748760003088688352603776881043445142773119001 : Int) * 559005099358032268541912309480744187749714223694320812964493254714432857947082752395247576725633216687488840994955802649 := rfl
  have hBridge19 : (q11EdgeS003G001082E0LogP4 * (q11EdgeS003G001082E0LogY ^ 2)) = q11EdgeS003G001082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E0LogY ^ 2) 4 q11EdgeS003G001082E0LogP4 q11EdgeS003G001082E0LogP5 q11EdgeS003G001082E0LogP4_exact hBridge19
theorem q11EdgeS003G001082E0LogP6_exact : (q11EdgeS003G001082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082E0LogP6 := by
  have hBridge1 : q11EdgeS003G001082E0LogP6 = N3.frac (207925324475023524268605610054709266920056357042254937525617390081937539023500542898868921123459669006178219040146154588234363219062801) (497621256561753933101537219168094926934271484889835608877004237260053766876090340981669371639337660396231157706794265740822709493874603078037521) := rfl
  have hBridge2 : q11EdgeS003G001082E0LogP5 = N3.frac (8542588562625822915098529962800467402413707403867594374506185318162748760003088688352603776881043445142773119001) (559005099358032268541912309480744187749714223694320812964493254714432857947082752395247576725633216687488840994955802649) := rfl
  have hBridge3 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hInt4 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge8 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge10 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge9.trans hBridge8
  have hInt11 : (559005099358032268541912309480744187749714223694320812964493254714432857947082752395247576725633216687488840994955802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (497621256561753933101537219168094926934271484889835608877004237260053766876090340981669371639337660396231157706794265740822709493874603078037521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8542588562625822915098529962800467402413707403867594374506185318162748760003088688352603776881043445142773119001 : Int) * (24339850029147533743801 : Int) * (497621256561753933101537219168094926934271484889835608877004237260053766876090340981669371639337660396231157706794265740822709493874603078037521 : Int) = (207925324475023524268605610054709266920056357042254937525617390081937539023500542898868921123459669006178219040146154588234363219062801 : Int) * 559005099358032268541912309480744187749714223694320812964493254714432857947082752395247576725633216687488840994955802649 * 890190907262255336134329 := rfl
  have hBridge15 : (q11EdgeS003G001082E0LogP5 * (q11EdgeS003G001082E0LogY ^ 2)) = N3.frac (207925324475023524268605610054709266920056357042254937525617390081937539023500542898868921123459669006178219040146154588234363219062801) (497621256561753933101537219168094926934271484889835608877004237260053766876090340981669371639337660396231157706794265740822709493874603078037521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (497621256561753933101537219168094926934271484889835608877004237260053766876090340981669371639337660396231157706794265740822709493874603078037521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (497621256561753933101537219168094926934271484889835608877004237260053766876090340981669371639337660396231157706794265740822709493874603078037521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207925324475023524268605610054709266920056357042254937525617390081937539023500542898868921123459669006178219040146154588234363219062801 : Int) * 497621256561753933101537219168094926934271484889835608877004237260053766876090340981669371639337660396231157706794265740822709493874603078037521 = (207925324475023524268605610054709266920056357042254937525617390081937539023500542898868921123459669006178219040146154588234363219062801 : Int) * 497621256561753933101537219168094926934271484889835608877004237260053766876090340981669371639337660396231157706794265740822709493874603078037521 := rfl
  have hBridge19 : (q11EdgeS003G001082E0LogP5 * (q11EdgeS003G001082E0LogY ^ 2)) = q11EdgeS003G001082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E0LogY ^ 2) 5 q11EdgeS003G001082E0LogP5 q11EdgeS003G001082E0LogP6 q11EdgeS003G001082E0LogP5_exact hBridge19
def q11EdgeS003G001082E0LogPositive : QI := ⟨((1919381114213 : Rat) / 1099511627776), ((59980659829 : Rat) / 34359738368)⟩
theorem q11EdgeS003G001082E0LogPositive_exact : logPos q11EdgeS003G001082E0LogArgument q11EdgeS003G001082E0LogK = q11EdgeS003G001082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082E0LogArgument q11EdgeS003G001082E0LogK q11EdgeS003G001082E0LogDown q11EdgeS003G001082E0LogUp q11EdgeS003G001082E0LogY q11EdgeS003G001082E0LogH0 q11EdgeS003G001082E0LogP6 q11EdgeS003G001082E0LogPositive
    q11EdgeS003G001082E0LogDown_exact q11EdgeS003G001082E0LogUp_exact q11EdgeS003G001082E0LogY_exact q11EdgeS003G001082E0LogH0_exact q11EdgeS003G001082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E0LogDown = N3.frac (393743474539) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G001082E0LogUp = N3.frac (787486949079) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082E0LogY = N3.frac (-156012339349) (943499288427) := rfl
  have hBridge7 : q11EdgeS003G001082E0LogH0 = N3.frac (72403764069606616573875278401279101048790664804347091499405649712353028689337971386726521881229926710216756759604483146596) (71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955) := rfl
  have hBridge8 : q11EdgeS003G001082E0LogP6 = N3.frac (207925324475023524268605610054709266920056357042254937525617390081937539023500542898868921123459669006178219040146154588234363219062801) (497621256561753933101537219168094926934271484889835608877004237260053766876090340981669371639337660396231157706794265740822709493874603078037521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (393743474539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393743474538 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (943499288427 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943499288426 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-156012339349 : Int) * 1 < (0 : Int) * 943499288427 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156012339348 rfl
  have hBridge16 : q11EdgeS003G001082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G001082E0LogY) = N3.frac (156012339349) (943499288427) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-156012339349) (943499288427))
  have hInt18 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-156012339349 : Int) * (72403764069606616573875278401279101048790664804347091499405649712353028689337971386726521881229926710216756759604483146596 : Int) * (67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785 : Int) = (-11295880610172400721859157661942205308485591003519109129386427454731444949168928290137230245992917199408735840925604239688486466206004 : Int) * 943499288427 * 71738987750947474462878746383362170761213325374104504330443301021685550103208953224056772346456262808227734594352661339955 := rfl
  have hBridge22 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogH0) = N3.frac (-11295880610172400721859157661942205308485591003519109129386427454731444949168928290137230245992917199408735840925604239688486466206004) (67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11295880610172400721859157661942205308485591003519109129386427454731444949168928290137230245992917199408735840925604239688486466206004 : Int) * (67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785 : Int) = (-22591761220344801443718315323884410616971182007038218258772854909462889898337856580274460491985834398817471681851208479376972932412008 : Int) * 1 * 67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogH0)) = N3.frac (-22591761220344801443718315323884410616971182007038218258772854909462889898337856580274460491985834398817471681851208479376972932412008) (67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (497621256561753933101537219168094926934271484889835608877004237260053766876090340981669371639337660396231157706794265740822709493874603078037521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (469505301472164440464368927424953908463673702593196579460459782418324609199352179395972848792295297065427076168966806829750170413032825319295465015107069467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156012339349 : Int) * (207925324475023524268605610054709266920056357042254937525617390081937539023500542898868921123459669006178219040146154588234363219062801 : Int) * (469505301472164440464368927424953908463673702593196579460459782418324609199352179395972848792295297065427076168966806829750170413032825319295465015107069467 : Int) = (32438916281248305342951635462900468606266852429080983245417414642198946253556296784624070310582704205907093886463734924177032837275349735354456549 : Int) * 943499288427 * 497621256561753933101537219168094926934271484889835608877004237260053766876090340981669371639337660396231157706794265740822709493874603078037521 := rfl
  have hBridge32 : ((-q11EdgeS003G001082E0LogY) * q11EdgeS003G001082E0LogP6) = N3.frac (32438916281248305342951635462900468606266852429080983245417414642198946253556296784624070310582704205907093886463734924177032837275349735354456549) (469505301472164440464368927424953908463673702593196579460459782418324609199352179395972848792295297065427076168966806829750170413032825319295465015107069467) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (943499288427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-156012339349 : Int) * (-156012339349 : Int) * (890190907262255336134329 : Int) = (24339850029147533743801 : Int) * 943499288427 * 943499288427 := rfl
  have hBridge37 : (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) = N3.frac (24339850029147533743801) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G001082E0LogY ^ 2) = (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogY) := pow_two q11EdgeS003G001082E0LogY
  have hBridge39 : (q11EdgeS003G001082E0LogY ^ 2) = N3.frac (24339850029147533743801) (890190907262255336134329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 890190907262255336134329 - (24339850029147533743801 : Int) * 1) * (890190907262255336134329 : Int) = (865851057233107802390528 : Int) * 1 * 890190907262255336134329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G001082E0LogY ^ 2)) = N3.frac (865851057233107802390528) (890190907262255336134329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (469505301472164440464368927424953908463673702593196579460459782418324609199352179395972848792295297065427076168966806829750170413032825319295465015107069467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (890190907262255336134329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (456667955536035348100771186374450534347653223266292665297081495117090545454013202842613389078576280911711965050063348954025616998104566810671767349251538944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (865851057233107802390528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (32438916281248305342951635462900468606266852429080983245417414642198946253556296784624070310582704205907093886463734924177032837275349735354456549 : Int) * 890190907262255336134329 * (456667955536035348100771186374450534347653223266292665297081495117090545454013202842613389078576280911711965050063348954025616998104566810671767349251538944 : Int) = (32438916281248305342951635462900468606266852429080983245417414642198946253556296784624070310582704205907093886463734924177032837275349735354456549 : Int) * 469505301472164440464368927424953908463673702593196579460459782418324609199352179395972848792295297065427076168966806829750170413032825319295465015107069467 * (865851057233107802390528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G001082E0LogY) * q11EdgeS003G001082E0LogP6) / ((1 : Rat) - (q11EdgeS003G001082E0LogY ^ 2))) = N3.frac (32438916281248305342951635462900468606266852429080983245417414642198946253556296784624070310582704205907093886463734924177032837275349735354456549) (456667955536035348100771186374450534347653223266292665297081495117090545454013202842613389078576280911711965050063348954025616998104566810671767349251538944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (456667955536035348100771186374450534347653223266292665297081495117090545454013202842613389078576280911711965050063348954025616998104566810671767349251538944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (228333977768017674050385593187225267173826611633146332648540747558545272727006601421306694539288140455855982525031674477012808499052283405335883674625769472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (32438916281248305342951635462900468606266852429080983245417414642198946253556296784624070310582704205907093886463734924177032837275349735354456549 : Int) * (228333977768017674050385593187225267173826611633146332648540747558545272727006601421306694539288140455855982525031674477012808499052283405335883674625769472 : Int) = (32438916281248305342951635462900468606266852429080983245417414642198946253556296784624070310582704205907093886463734924177032837275349735354456549 : Int) * 1 * 456667955536035348100771186374450534347653223266292665297081495117090545454013202842613389078576280911711965050063348954025616998104566810671767349251538944 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G001082E0LogY) * q11EdgeS003G001082E0LogP6) / ((1 : Rat) - (q11EdgeS003G001082E0LogY ^ 2)))) = N3.frac (32438916281248305342951635462900468606266852429080983245417414642198946253556296784624070310582704205907093886463734924177032837275349735354456549) (228333977768017674050385593187225267173826611633146332648540747558545272727006601421306694539288140455855982525031674477012808499052283405335883674625769472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G001082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G001082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G001082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G001082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((787486949079 : Int) * 549755813888 - (393743474539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G001082E0LogUp - q11EdgeS003G001082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (787486949078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (393743474539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (787486949078 : Int) = (1 : Int) * 1099511627776 * (393743474539 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G001082E0LogUp - q11EdgeS003G001082E0LogDown) / q11EdgeS003G001082E0LogDown) = N3.frac (1) (787486949078) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (228333977768017674050385593187225267173826611633146332648540747558545272727006601421306694539288140455855982525031674477012808499052283405335883674625769472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22591761220344801443718315323884410616971182007038218258772854909462889898337856580274460491985834398817471681851208479376972932412008 : Int) * 228333977768017674050385593187225267173826611633146332648540747558545272727006601421306694539288140455855982525031674477012808499052283405335883674625769472 - (32438916281248305342951635462900468606266852429080983245417414642198946253556296784624070310582704205907093886463734924177032837275349735354456549 : Int) * 67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785) * (87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720 : Int) = (-29341650518579190835337736065998927786765519494103193129969666501599971506430050922615141713271932929345063696259750252764862139254123523872975991064584761701 : Int) * 67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785 * 228333977768017674050385593187225267173826611633146332648540747558545272727006601421306694539288140455855982525031674477012808499052283405335883674625769472 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082E0LogY) * q11EdgeS003G001082E0LogP6) / ((1 : Rat) - (q11EdgeS003G001082E0LogY ^ 2))))) = N3.frac (-29341650518579190835337736065998927786765519494103193129969666501599971506430050922615141713271932929345063696259750252764862139254123523872975991064584761701) (87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G001082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8383615631169014407100529992778942857925724552036413008660143643383019447316888956756885280382722289610343291486472575535767676557076369386130830262272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-29341650518579190835337736065998927786765519494103193129969666501599971506430050922615141713271932929345063696259750252764862139254123523872975991064584761701 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720) * (8383615631169014407100529992778942857925724552036413008660143643383019447316888956756885280382722289610343291486472575535767676557076369386130830262272000000000000000000000 : Int) = (14635000762875556001378009552962343662892045163962853014474197132101456593518976343466544845869565202866111681781900377060624331989529967466936889998871885796911833808543147 : Int) * 87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082E0LogY) * q11EdgeS003G001082E0LogP6) / ((1 : Rat) - (q11EdgeS003G001082E0LogY ^ 2))))) + ((q11EdgeS003G001082E0LogK : Rat) * L2.lo)) = N3.frac (14635000762875556001378009552962343662892045163962853014474197132101456593518976343466544845869565202866111681781900377060624331989529967466936889998871885796911833808543147) (8383615631169014407100529992778942857925724552036413008660143643383019447316888956756885280382722289610343291486472575535767676557076369386130830262272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (228333977768017674050385593187225267173826611633146332648540747558545272727006601421306694539288140455855982525031674477012808499052283405335883674625769472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22591761220344801443718315323884410616971182007038218258772854909462889898337856580274460491985834398817471681851208479376972932412008 : Int) * 228333977768017674050385593187225267173826611633146332648540747558545272727006601421306694539288140455855982525031674477012808499052283405335883674625769472 + (32438916281248305342951635462900468606266852429080983245417414642198946253556296784624070310582704205907093886463734924177032837275349735354456549 : Int) * 67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785) * (87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720 : Int) = (-29341650493601225298776540951926168480332158667277716759577309402628562231936862307376793189111398790196381457711287960187786247637808239170956694841653218971 : Int) * 67685683895492211250778851238684007865034837421618023408108794587429278618525703776193092207131815074640572350737947466941254844200785 * 228333977768017674050385593187225267173826611633146332648540747558545272727006601421306694539288140455855982525031674477012808499052283405335883674625769472 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082E0LogY) * q11EdgeS003G001082E0LogP6) / ((1 : Rat) - (q11EdgeS003G001082E0LogY ^ 2))))) = N3.frac (-29341650493601225298776540951926168480332158667277716759577309402628562231936862307376793189111398790196381457711287960187786247637808239170956694841653218971) (87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (787486949078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29341650493601225298776540951926168480332158667277716759577309402628562231936862307376793189111398790196381457711287960187786247637808239170956694841653218971 : Int) * 787486949078 + (1 : Int) * 87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720) * (87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720 : Int) = (-29341650493489593504060944307134558206822297456196040698664723275034838174095073930655088245449011704982655913887914754222547978516523606578683819257962712731 : Int) * 87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720 * 787486949078 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082E0LogY) * q11EdgeS003G001082E0LogP6) / ((1 : Rat) - (q11EdgeS003G001082E0LogY ^ 2))))) + ((q11EdgeS003G001082E0LogUp - q11EdgeS003G001082E0LogDown) / q11EdgeS003G001082E0LogDown)) = N3.frac (-29341650493489593504060944307134558206822297456196040698664723275034838174095073930655088245449011704982655913887914754222547978516523606578683819257962712731) (87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G001082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8383615631169014407100529992778942857925724552036413008660143643383019447316888956756885280382722289610343291486472575535767676557076369386130830262272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-29341650493489593504060944307134558206822297456196040698664723275034838174095073930655088245449011704982655913887914754222547978516523606578683819257962712731 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720) * (8383615631169014407100529992778942857925724552036413008660143643383019447316888956756885280382722289610343291486472575535767676557076369386130830262272000000000000000000000 : Int) = (14635000765268286459784507270169911830909567727710106204981200245180662807140501302591126493534838282643258690159425067761997224422125363634238255433807211066912572490736213 : Int) * 87908581440686804509398453377081727861923245478761338069688187810039929999897541547203077397625934075504553272137194673649931272135129111054315214730921246720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082E0LogY) * q11EdgeS003G001082E0LogP6) / ((1 : Rat) - (q11EdgeS003G001082E0LogY ^ 2))))) + ((q11EdgeS003G001082E0LogUp - q11EdgeS003G001082E0LogDown) / q11EdgeS003G001082E0LogDown)) + ((q11EdgeS003G001082E0LogK : Rat) * L2.hi)) = N3.frac (14635000765268286459784507270169911830909567727710106204981200245180662807140501302591126493534838282643258690159425067761997224422125363634238255433807211066912572490736213) (8383615631169014407100529992778942857925724552036413008660143643383019447316888956756885280382722289610343291486472575535767676557076369386130830262272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8383615631169014407100529992778942857925724552036413008660143643383019447316888956756885280382722289610343291486472575535767676557076369386130830262272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1919381114213 : Int) * 8383615631169014407100529992778942857925724552036413008660143643383019447316888956756885280382722289610343291486472575535767676557076369386130830262272000000000000000000000 ≤ (14635000762875556001378009552962343662892045163962853014474197132101456593518976343466544845869565202866111681781900377060624331989529967466936889998871885796911833808543147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5598245174516146425632376768615037307524634031598852986454251205319872237311541660140247074234935401090638747685661036209281556619547565532271579373369344788465093099651072 rfl
  have hInt115 : (14635000762875556001378009552962343662892045163962853014474197132101456593518976343466544845869565202866111681781900377060624331989529967466936889998871885796911833808543147 : Int) * 1099511627776 < ((1919381114213 : Int)+1) * 8383615631169014407100529992778942857925724552036413008660143643383019447316888956756885280382722289610343291486472575535767676557076369386130830262272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2785370456652867981468153224163905550401090520437560022205892438063147210005347296616638206147786888519704543800811539326486119937528803853859250888902655211534906900348927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082E0LogY) * q11EdgeS003G001082E0LogP6) / ((1 : Rat) - (q11EdgeS003G001082E0LogY ^ 2))))) + ((q11EdgeS003G001082E0LogK : Rat) * L2.lo))) = N3.frac (1919381114213) 1099511627776 := root129_rdn_cert (1919381114213 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8383615631169014407100529992778942857925724552036413008660143643383019447316888956756885280382722289610343291486472575535767676557076369386130830262272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1919381114528 : Int)-1) * 8383615631169014407100529992778942857925724552036413008660143643383019447316888956756885280382722289610343291486472575535767676557076369386130830262272000000000000000000000 < (14635000765268286459784507270169911830909567727710106204981200245180662807140501302591126493534838282643258690159425067761997224422125363634238255433807211066912572490736213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3977898139188590738187360719455476875398206435329591856386566740028257578289040637938782967383750969863726627630712394502547518010683512800352581922500233968972236259852287 rfl
  have hInt119 : (14635000765268286459784507270169911830909567727710106204981200245180662807140501302591126493534838282643258690159425067761997224422125363634238255433807211066912572490736213 : Int) * 1099511627776 ≤ (1919381114528 : Int) * 8383615631169014407100529992778942857925724552036413008660143643383019447316888956756885280382722289610343291486472575535767676557076369386130830262272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4405717491980423668913169273323465982527518116706821152273576903354761869027848318818102312998971319746616663855760181033220158546392856585778248339771766031027763740147712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082E0LogY) * q11EdgeS003G001082E0LogP6) / ((1 : Rat) - (q11EdgeS003G001082E0LogY ^ 2))))) + ((q11EdgeS003G001082E0LogUp - q11EdgeS003G001082E0LogDown) / q11EdgeS003G001082E0LogDown)) + ((q11EdgeS003G001082E0LogK : Rat) * L2.hi))) = N3.frac (1919381114528) 1099511627776 := root129_rup_cert (1919381114528 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G001082E0LogPositive.lo = N3.frac (1919381114213) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G001082E0LogPositive.hi = N3.frac (59980659829) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1919381114213 : Int) * 1099511627776 = (1919381114213 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G001082E0LogY) * q11EdgeS003G001082E0LogP6) / ((1 : Rat) - (q11EdgeS003G001082E0LogY ^ 2))))) + ((q11EdgeS003G001082E0LogK : Rat) * L2.lo))) = q11EdgeS003G001082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1919381114528 : Int) * 34359738368 = (59980659829 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G001082E0LogY * q11EdgeS003G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G001082E0LogY) * q11EdgeS003G001082E0LogP6) / ((1 : Rat) - (q11EdgeS003G001082E0LogY ^ 2))))) + ((q11EdgeS003G001082E0LogUp - q11EdgeS003G001082E0LogDown) / q11EdgeS003G001082E0LogDown)) + ((q11EdgeS003G001082E0LogK : Rat) * L2.hi))) = q11EdgeS003G001082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G001082E0LogValue : QI := ⟨((1919381114213 : Rat) / 1099511627776), ((59980659829 : Rat) / 34359738368)⟩
theorem q11EdgeS003G001082E0LogValue_exact : logI q11EdgeS003G001082E0LogArgument = q11EdgeS003G001082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082E0LogArgument q11EdgeS003G001082E0LogK q11EdgeS003G001082E0LogPositive q11EdgeS003G001082E0LogValue q11EdgeS003G001082E0LogK_exact q11EdgeS003G001082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E0LogArgument = N3.frac (145756362770734518975258615097129415068709921) (25438646296984620828154076727231648025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25438646296984620828154076727231648025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25438646296984620828154076727231648024999999 rfl
  have hInt7 : (0 : Int) * 25438646296984620828154076727231648025000000 < (145756362770734518975258615097129415068709921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145756362770734518975258615097129415068709920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082E0LogPositive.lo = N3.frac (1919381114213) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G001082E0LogPositive.hi = N3.frac (59980659829) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G001082E0LogValue.lo = N3.frac (1919381114213) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G001082E0LogValue.hi = N3.frac (59980659829) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1919381114213 : Int) * 1099511627776 = (1919381114213 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G001082E0LogPositive.lo = q11EdgeS003G001082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (59980659829 : Int) * 34359738368 = (59980659829 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G001082E0LogPositive.hi = q11EdgeS003G001082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082E0AtanMagnitude : Rat := ((12025440181895960822161 : Rat) / 1070117377850000000000)
def q11EdgeS003G001082E0AtanReduced : Rat := ((1070117377850000000000 : Rat) / 12025440181895960822161)
def q11EdgeS003G001082E0AtanRatio : Rat := ((1070117377850000000000 : Rat) / 12025440181895960822161)
def q11EdgeS003G001082E0AtanDown : Rat := ((97843112787 : Rat) / 1099511627776)
def q11EdgeS003G001082E0AtanUp : Rat := ((24460778197 : Rat) / 274877906944)
def q11EdgeS003G001082E0AtanIndex : Nat := 0
theorem q11EdgeS003G001082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082E0AtanArgument = q11EdgeS003G001082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082E0AtanArgument = N3.frac (12025440181895960822161) (1070117377850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (0 : Int) * 1070117377850000000000 ≤ (12025440181895960822161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025440181895960822161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082E0AtanMagnitude = N3.frac (12025440181895960822161) (1070117377850000000000) := rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12025440181895960822161 : Int) * 1070117377850000000000 = (12025440181895960822161 : Int) * 1070117377850000000000 := rfl
  have hBridge11 : q11EdgeS003G001082E0AtanArgument = q11EdgeS003G001082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082E0AtanMagnitude = q11EdgeS003G001082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G001082E0AtanMagnitude = N3.frac (12025440181895960822161) (1070117377850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt5 : (1 : Int) * 1070117377850000000000 < (12025440181895960822161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10955322804045960822160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1070117377850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12025440181895960822161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12025440181895960822161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1070117377850000000000 * (12025440181895960822161 : Int) = (1070117377850000000000 : Int) * 1 * (12025440181895960822161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082E0AtanMagnitude) = N3.frac (1070117377850000000000) (12025440181895960822161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082E0AtanReduced = N3.frac (1070117377850000000000) (12025440181895960822161) := rfl
  have hInt14 : (12025440181895960822161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12025440181895960822161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070117377850000000000 : Int) * 12025440181895960822161 = (1070117377850000000000 : Int) * 12025440181895960822161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082E0AtanMagnitude) = q11EdgeS003G001082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082E0AtanIndex_exact : atIdx q11EdgeS003G001082E0AtanReduced = q11EdgeS003G001082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G001082E0AtanReduced = N3.frac (1070117377850000000000) (12025440181895960822161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12025440181895960822161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12025440181895960822160 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1070117377850000000000 : Int) * 8 < (1 : Int) * 12025440181895960822161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3464501159095960822160 rfl
  have hBridge13 : q11EdgeS003G001082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G001082E0AtanIndex]
theorem q11EdgeS003G001082E0AtanRatio_exact : (q11EdgeS003G001082E0AtanReduced - (q11EdgeS003G001082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082E0AtanReduced * ((q11EdgeS003G001082E0AtanIndex : Rat) / 4)) = q11EdgeS003G001082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G001082E0AtanReduced = N3.frac (1070117377850000000000) (12025440181895960822161) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G001082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G001082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G001082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12025440181895960822161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12025440181895960822161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1070117377850000000000 : Int) * 1 - (0 : Int) * 12025440181895960822161) * (12025440181895960822161 : Int) = (1070117377850000000000 : Int) * 12025440181895960822161 * 1 := rfl
  have hBridge16 : (q11EdgeS003G001082E0AtanReduced - ((q11EdgeS003G001082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1070117377850000000000) (12025440181895960822161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12025440181895960822161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070117377850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12025440181895960822161 * 1 := rfl
  have hBridge22 : (q11EdgeS003G001082E0AtanReduced * ((q11EdgeS003G001082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082E0AtanReduced * ((q11EdgeS003G001082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12025440181895960822161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12025440181895960822161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1070117377850000000000 : Int) * 1 * (12025440181895960822161 : Int) = (1070117377850000000000 : Int) * 12025440181895960822161 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082E0AtanReduced - ((q11EdgeS003G001082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082E0AtanReduced * ((q11EdgeS003G001082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1070117377850000000000) (12025440181895960822161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082E0AtanRatio = N3.frac (1070117377850000000000) (12025440181895960822161) := rfl
  have hInt35 : (12025440181895960822161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12025440181895960822161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1070117377850000000000 : Int) * 12025440181895960822161 = (1070117377850000000000 : Int) * 12025440181895960822161 := rfl
  have hBridge38 : ((q11EdgeS003G001082E0AtanReduced - ((q11EdgeS003G001082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082E0AtanReduced * ((q11EdgeS003G001082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082E0AtanDown_exact : rdn q11EdgeS003G001082E0AtanRatio = q11EdgeS003G001082E0AtanDown := by
  have hBridge1 : q11EdgeS003G001082E0AtanRatio = N3.frac (1070117377850000000000) (12025440181895960822161) := rfl
  have hInt2 : 0 < (12025440181895960822161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97843112787 : Int) * 12025440181895960822161 ≤ (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 670056939168027927293 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 < ((97843112787 : Int)+1) * 12025440181895960822161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11355383242727932894867 rfl
  have hBridge5 : (rdn q11EdgeS003G001082E0AtanRatio) = N3.frac (97843112787) 1099511627776 := root129_rdn_cert (97843112787 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97843112787 : Int) * 1099511627776 = (97843112787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082E0AtanRatio) = q11EdgeS003G001082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082E0AtanUp_exact : rup q11EdgeS003G001082E0AtanRatio = q11EdgeS003G001082E0AtanUp := by
  have hBridge1 : q11EdgeS003G001082E0AtanRatio = N3.frac (1070117377850000000000) (12025440181895960822161) := rfl
  have hInt2 : 0 < (12025440181895960822161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97843112788 : Int)-1) * 12025440181895960822161 < (1070117377850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670056939168027927292 rfl
  have hInt4 : (1070117377850000000000 : Int) * 1099511627776 ≤ (97843112788 : Int) * 12025440181895960822161 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11355383242727932894868 rfl
  have hBridge5 : (rup q11EdgeS003G001082E0AtanRatio) = N3.frac (97843112788) 1099511627776 := root129_rup_cert (97843112788 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082E0AtanUp = N3.frac (24460778197) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97843112788 : Int) * 274877906944 = (24460778197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082E0AtanRatio) = q11EdgeS003G001082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082E0AtanH0 : Rat := ((141650627318723787608234755382352426070051902294178918917212185390589933356670794148901732812972004613263911217834963056851 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G001082E0AtanH1 : Rat := ((116924245979033132267170090018798155759447246808787747726297029056392452161868913894154150791543023 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G001082E0AtanH2 : Rat := ((19326058318932340340124754667741552983905293824863697131103440121994111651 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G001082E0AtanH3 : Rat := ((15978142856872414671438716231373330766687768794231 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G001082E0AtanH4 : Rat := ((13212024543282274495601615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G001082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082E0AtanP1 : Rat := ((9573274719849602907369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G001082E0AtanP2 : Rat := ((91647588861711493030330918108831857594502161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G001082E0AtanP3 : Rat := ((877367545584992681249280544299190241056690288660825777655753324409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G001082E0AtanP4 : Rat := ((8399280544165304518763976193561972948355647813643691802890163819697593697718773433669921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G001082E0AtanP5 : Rat := ((80408620098382325876550353550223793774607969952225465280719045290061524429692631600196239352205762957084547849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G001082E0AtanP6 : Rat := ((769773810045834210523514045451310923491319049031059698519529621751459682394663620115090253067907735187738409259833404059455195199281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G001082E0AtanH6_exact : hsum (-q11EdgeS003G001082E0AtanDown ^ 2) 6 0 = q11EdgeS003G001082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge8 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (-9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082E0AtanH5_exact : hsum (-q11EdgeS003G001082E0AtanDown ^ 2) 5 1 = q11EdgeS003G001082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge8 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (-9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9573274719849602907369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH6)) = q11EdgeS003G001082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082E0AtanDown ^ 2) 5 0 q11EdgeS003G001082E0AtanH6 q11EdgeS003G001082E0AtanH5 q11EdgeS003G001082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2e03d957f89fd549 : q11EdgeS003G001082E0AtanH4 = N3.frac (13212024543282274495601615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanH4_exact : hsum (-q11EdgeS003G001082E0AtanDown ^ 2) 4 2 = q11EdgeS003G001082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge8 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (-9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E0AtanH4 = N3.frac (13212024543282274495601615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e03d957f89fd549
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9573274719849602907369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9573274719849602907369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH5) = N3.frac (-9573274719849602907369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9573274719849602907369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13212024543282274495601615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH5)) = N3.frac (13212024543282274495601615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13212024543282274495601615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13212024543282274495601615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH5)) = q11EdgeS003G001082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082E0AtanDown ^ 2) 4 1 q11EdgeS003G001082E0AtanH5 q11EdgeS003G001082E0AtanH4 q11EdgeS003G001082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_03b20881703c544f : q11EdgeS003G001082E0AtanH3 = N3.frac (15978142856872414671438716231373330766687768794231) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanH3_exact : hsum (-q11EdgeS003G001082E0AtanDown ^ 2) 3 3 = q11EdgeS003G001082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge8 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (-9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E0AtanH3 = N3.frac (15978142856872414671438716231373330766687768794231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03b20881703c544f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082E0AtanH4 = N3.frac (13212024543282274495601615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e03d957f89fd549
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9573274719849602907369 : Int) * (13212024543282274495601615 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14053593395359632685973846929397492789641311215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH4) = N3.frac (-14053593395359632685973846929397492789641311215) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14053593395359632685973846929397492789641311215 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15978142856872414671438716231373330766687768794231 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH4)) = N3.frac (15978142856872414671438716231373330766687768794231) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15978142856872414671438716231373330766687768794231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15978142856872414671438716231373330766687768794231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH4)) = q11EdgeS003G001082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082E0AtanDown ^ 2) 3 2 q11EdgeS003G001082E0AtanH4 q11EdgeS003G001082E0AtanH3 q11EdgeS003G001082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_01623eb0dc84ecbc : q11EdgeS003G001082E0AtanH2 = N3.frac (19326058318932340340124754667741552983905293824863697131103440121994111651) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanH2_exact : hsum (-q11EdgeS003G001082E0AtanDown ^ 2) 2 4 = q11EdgeS003G001082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge8 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (-9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E0AtanH2 = N3.frac (19326058318932340340124754667741552983905293824863697131103440121994111651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01623eb0dc84ecbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082E0AtanH3 = N3.frac (15978142856872414671438716231373330766687768794231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03b20881703c544f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9573274719849602907369 : Int) * (15978142856872414671438716231373330766687768794231 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-21851878725977457058303568086110138039405808153622281646845618444941177 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH3) = N3.frac (-21851878725977457058303568086110138039405808153622281646845618444941177) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-21851878725977457058303568086110138039405808153622281646845618444941177 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19326058318932340340124754667741552983905293824863697131103440121994111651 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH3)) = N3.frac (19326058318932340340124754667741552983905293824863697131103440121994111651) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19326058318932340340124754667741552983905293824863697131103440121994111651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19326058318932340340124754667741552983905293824863697131103440121994111651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH3)) = q11EdgeS003G001082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082E0AtanDown ^ 2) 2 3 q11EdgeS003G001082E0AtanH3 q11EdgeS003G001082E0AtanH2 q11EdgeS003G001082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7f47430dd15f1293 : q11EdgeS003G001082E0AtanH1 = N3.frac (116924245979033132267170090018798155759447246808787747726297029056392452161868913894154150791543023) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanH1_exact : hsum (-q11EdgeS003G001082E0AtanDown ^ 2) 1 5 = q11EdgeS003G001082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge8 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (-9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E0AtanH1 = N3.frac (116924245979033132267170090018798155759447246808787747726297029056392452161868913894154150791543023) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f47430dd15f1293
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082E0AtanH2 = N3.frac (19326058318932340340124754667741552983905293824863697131103440121994111651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01623eb0dc84ecbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-9573274719849602907369 : Int) * (19326058318932340340124754667741552983905293824863697131103440121994111651 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-185013665538974088185367940175736847900500640276051540263419791276544252022105452369587996656219 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH2) = N3.frac (-185013665538974088185367940175736847900500640276051540263419791276544252022105452369587996656219) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-185013665538974088185367940175736847900500640276051540263419791276544252022105452369587996656219 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116924245979033132267170090018798155759447246808787747726297029056392452161868913894154150791543023 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH2)) = N3.frac (116924245979033132267170090018798155759447246808787747726297029056392452161868913894154150791543023) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116924245979033132267170090018798155759447246808787747726297029056392452161868913894154150791543023 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116924245979033132267170090018798155759447246808787747726297029056392452161868913894154150791543023 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH2)) = q11EdgeS003G001082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082E0AtanDown ^ 2) 1 4 q11EdgeS003G001082E0AtanH2 q11EdgeS003G001082E0AtanH1 q11EdgeS003G001082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c744762fd2a1d5c5 : q11EdgeS003G001082E0AtanH0 = N3.frac (141650627318723787608234755382352426070051902294178918917212185390589933356670794148901732812972004613263911217834963056851) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanH0_exact : hsum (-q11EdgeS003G001082E0AtanDown ^ 2) 0 6 = q11EdgeS003G001082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge8 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (-9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082E0AtanH0 = N3.frac (141650627318723787608234755382352426070051902294178918917212185390589933356670794148901732812972004613263911217834963056851) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c744762fd2a1d5c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082E0AtanH1 = N3.frac (116924245979033132267170090018798155759447246808787747726297029056392452161868913894154150791543023) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f47430dd15f1293
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-9573274719849602907369 : Int) * (116924245979033132267170090018798155759447246808787747726297029056392452161868913894154150791543023 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-373115976056184822840799077813227018081916311428374288474079219145685854255471555728761617435576115710763240666149078829 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH1) = N3.frac (-373115976056184822840799077813227018081916311428374288474079219145685854255471555728761617435576115710763240666149078829) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-373115976056184822840799077813227018081916311428374288474079219145685854255471555728761617435576115710763240666149078829 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141650627318723787608234755382352426070051902294178918917212185390589933356670794148901732812972004613263911217834963056851 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH1)) = N3.frac (141650627318723787608234755382352426070051902294178918917212185390589933356670794148901732812972004613263911217834963056851) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141650627318723787608234755382352426070051902294178918917212185390589933356670794148901732812972004613263911217834963056851 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141650627318723787608234755382352426070051902294178918917212185390589933356670794148901732812972004613263911217834963056851 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082E0AtanDown ^ 2)) * q11EdgeS003G001082E0AtanH1)) = q11EdgeS003G001082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082E0AtanDown ^ 2) 0 5 q11EdgeS003G001082E0AtanH1 q11EdgeS003G001082E0AtanH0 q11EdgeS003G001082E0AtanH1_exact hBridge33
theorem q11EdgeS003G001082E0AtanP0_exact : (q11EdgeS003G001082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G001082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_acd5335d31d055f1 : q11EdgeS003G001082E0AtanP1 = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanP1_exact : (q11EdgeS003G001082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G001082E0AtanP1 = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_acd5335d31d055f1
  have hBridge2 : q11EdgeS003G001082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge10 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9573274719849602907369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E0AtanP0 * (q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9573274719849602907369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9573274719849602907369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082E0AtanP0 * (q11EdgeS003G001082E0AtanDown ^ 2)) = q11EdgeS003G001082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E0AtanDown ^ 2) 0 q11EdgeS003G001082E0AtanP0 q11EdgeS003G001082E0AtanP1 q11EdgeS003G001082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8d6f31a6b44550f1 : q11EdgeS003G001082E0AtanP2 = N3.frac (91647588861711493030330918108831857594502161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanP2_exact : (q11EdgeS003G001082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G001082E0AtanP2 = N3.frac (91647588861711493030330918108831857594502161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d6f31a6b44550f1
  have hBridge2 : q11EdgeS003G001082E0AtanP1 = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_acd5335d31d055f1
  have hBridge3 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge10 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9573274719849602907369 : Int) * (9573274719849602907369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (91647588861711493030330918108831857594502161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E0AtanP1 * (q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (91647588861711493030330918108831857594502161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91647588861711493030330918108831857594502161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (91647588861711493030330918108831857594502161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082E0AtanP1 * (q11EdgeS003G001082E0AtanDown ^ 2)) = q11EdgeS003G001082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E0AtanDown ^ 2) 1 q11EdgeS003G001082E0AtanP1 q11EdgeS003G001082E0AtanP2 q11EdgeS003G001082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c248d76e05fd3ca0 : q11EdgeS003G001082E0AtanP3 = N3.frac (877367545584992681249280544299190241056690288660825777655753324409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanP3_exact : (q11EdgeS003G001082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G001082E0AtanP3 = N3.frac (877367545584992681249280544299190241056690288660825777655753324409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c248d76e05fd3ca0
  have hBridge2 : q11EdgeS003G001082E0AtanP2 = N3.frac (91647588861711493030330918108831857594502161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d6f31a6b44550f1
  have hBridge3 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge10 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91647588861711493030330918108831857594502161 : Int) * (9573274719849602907369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (877367545584992681249280544299190241056690288660825777655753324409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E0AtanP2 * (q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (877367545584992681249280544299190241056690288660825777655753324409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (877367545584992681249280544299190241056690288660825777655753324409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (877367545584992681249280544299190241056690288660825777655753324409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082E0AtanP2 * (q11EdgeS003G001082E0AtanDown ^ 2)) = q11EdgeS003G001082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E0AtanDown ^ 2) 2 q11EdgeS003G001082E0AtanP2 q11EdgeS003G001082E0AtanP3 q11EdgeS003G001082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0021c75e6b364058 : q11EdgeS003G001082E0AtanP4 = N3.frac (8399280544165304518763976193561972948355647813643691802890163819697593697718773433669921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanP4_exact : (q11EdgeS003G001082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G001082E0AtanP4 = N3.frac (8399280544165304518763976193561972948355647813643691802890163819697593697718773433669921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0021c75e6b364058
  have hBridge2 : q11EdgeS003G001082E0AtanP3 = N3.frac (877367545584992681249280544299190241056690288660825777655753324409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c248d76e05fd3ca0
  have hBridge3 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge10 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (877367545584992681249280544299190241056690288660825777655753324409 : Int) * (9573274719849602907369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8399280544165304518763976193561972948355647813643691802890163819697593697718773433669921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E0AtanP3 * (q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (8399280544165304518763976193561972948355647813643691802890163819697593697718773433669921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8399280544165304518763976193561972948355647813643691802890163819697593697718773433669921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8399280544165304518763976193561972948355647813643691802890163819697593697718773433669921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082E0AtanP3 * (q11EdgeS003G001082E0AtanDown ^ 2)) = q11EdgeS003G001082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E0AtanDown ^ 2) 3 q11EdgeS003G001082E0AtanP3 q11EdgeS003G001082E0AtanP4 q11EdgeS003G001082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e18dfcb665256203 : q11EdgeS003G001082E0AtanP5 = N3.frac (80408620098382325876550353550223793774607969952225465280719045290061524429692631600196239352205762957084547849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanP5_exact : (q11EdgeS003G001082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G001082E0AtanP5 = N3.frac (80408620098382325876550353550223793774607969952225465280719045290061524429692631600196239352205762957084547849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e18dfcb665256203
  have hBridge2 : q11EdgeS003G001082E0AtanP4 = N3.frac (8399280544165304518763976193561972948355647813643691802890163819697593697718773433669921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0021c75e6b364058
  have hBridge3 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge10 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8399280544165304518763976193561972948355647813643691802890163819697593697718773433669921 : Int) * (9573274719849602907369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (80408620098382325876550353550223793774607969952225465280719045290061524429692631600196239352205762957084547849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E0AtanP4 * (q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (80408620098382325876550353550223793774607969952225465280719045290061524429692631600196239352205762957084547849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80408620098382325876550353550223793774607969952225465280719045290061524429692631600196239352205762957084547849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (80408620098382325876550353550223793774607969952225465280719045290061524429692631600196239352205762957084547849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082E0AtanP4 * (q11EdgeS003G001082E0AtanDown ^ 2)) = q11EdgeS003G001082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E0AtanDown ^ 2) 4 q11EdgeS003G001082E0AtanP4 q11EdgeS003G001082E0AtanP5 q11EdgeS003G001082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_58e1dfaf94a1f7a2 : q11EdgeS003G001082E0AtanP6 = N3.frac (769773810045834210523514045451310923491319049031059698519529621751459682394663620115090253067907735187738409259833404059455195199281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanP6_exact : (q11EdgeS003G001082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G001082E0AtanP6 = N3.frac (769773810045834210523514045451310923491319049031059698519529621751459682394663620115090253067907735187738409259833404059455195199281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_58e1dfaf94a1f7a2
  have hBridge2 : q11EdgeS003G001082E0AtanP5 = N3.frac (80408620098382325876550353550223793774607969952225465280719045290061524429692631600196239352205762957084547849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e18dfcb665256203
  have hBridge3 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97843112787 : Int) * (97843112787 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9573274719849602907369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082E0AtanDown ^ 2) = (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanDown) := pow_two q11EdgeS003G001082E0AtanDown
  have hBridge10 : (q11EdgeS003G001082E0AtanDown ^ 2) = N3.frac (9573274719849602907369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80408620098382325876550353550223793774607969952225465280719045290061524429692631600196239352205762957084547849 : Int) * (9573274719849602907369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (769773810045834210523514045451310923491319049031059698519529621751459682394663620115090253067907735187738409259833404059455195199281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082E0AtanP5 * (q11EdgeS003G001082E0AtanDown ^ 2)) = N3.frac (769773810045834210523514045451310923491319049031059698519529621751459682394663620115090253067907735187738409259833404059455195199281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (769773810045834210523514045451310923491319049031059698519529621751459682394663620115090253067907735187738409259833404059455195199281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (769773810045834210523514045451310923491319049031059698519529621751459682394663620115090253067907735187738409259833404059455195199281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082E0AtanP5 * (q11EdgeS003G001082E0AtanDown ^ 2)) = q11EdgeS003G001082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082E0AtanDown ^ 2) 5 q11EdgeS003G001082E0AtanP5 q11EdgeS003G001082E0AtanP6 q11EdgeS003G001082E0AtanP5_exact hBridge19
def q11EdgeS003G001082E0AtanSeries : QI := ⟨((217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171 : Rat) / (715 * 2 ^ 520)), ((217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G001082E0AtanShifted : QI := ⟨((217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171 : Rat) / (715 * 2 ^ 520)), ((217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G001082E0AtanPositive : QI := ⟨((69373638649020915850564508586392625633670069486710880930291998610406325743425807269763738339338511949255141056546359786486910067961291502290580471839629411649124336827156239 : Rat) / (13637542724609375 * 2 ^ 520)), ((69373638649063646851521532350481337943820394793135187729917449549645003284516431085940168040733558415540658729288918751611638379403212001565158354153246443754092905163077873 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS003G001082E0AtanValue : QI := ⟨((101845172547 : Rat) / 68719476736), ((814761380377 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d0fb5887314d867c : q11EdgeS003G001082E0AtanSeries.lo = N3.frac (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8dc1bc10f6736642 : q11EdgeS003G001082E0AtanSeries.hi = N3.frac (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanSeries_exact : atser q11EdgeS003G001082E0AtanRatio = q11EdgeS003G001082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082E0AtanRatio q11EdgeS003G001082E0AtanDown q11EdgeS003G001082E0AtanUp q11EdgeS003G001082E0AtanH0 q11EdgeS003G001082E0AtanP6 q11EdgeS003G001082E0AtanSeries
    q11EdgeS003G001082E0AtanDown_exact q11EdgeS003G001082E0AtanUp_exact q11EdgeS003G001082E0AtanH0_exact q11EdgeS003G001082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E0AtanDown = N3.frac (97843112787) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082E0AtanUp = N3.frac (24460778197) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G001082E0AtanH0 = N3.frac (141650627318723787608234755382352426070051902294178918917212185390589933356670794148901732812972004613263911217834963056851) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c744762fd2a1d5c5
  have hBridge7 : q11EdgeS003G001082E0AtanP6 = N3.frac (769773810045834210523514045451310923491319049031059698519529621751459682394663620115090253067907735187738409259833404059455195199281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_58e1dfaf94a1f7a2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (97843112787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97843112787 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G001082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (97843112787 : Int) * (141650627318723787608234755382352426070051902294178918917212185390589933356670794148901732812972004613263911217834963056851 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (13859538305095194947852346140848863733355167439113252017174519770782244497883554010739851915799358624049065181483380816323450686053737 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanH0) = N3.frac (13859538305095194947852346140848863733355167439113252017174519770782244497883554010739851915799358624049065181483380816323450686053737) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (97843112787 : Int) * (769773810045834210523514045451310923491319049031059698519529621751459682394663620115090253067907735187738409259833404059455195199281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (75317065716793270299755287064671259004166257529747557148376553703215518186424270829846497551607669304083617796661844942219418317656351824306147 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanP6) = N3.frac (75317065716793270299755287064671259004166257529747557148376553703215518186424270829846497551607669304083617796661844942219418317656351824306147) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (75317065716793270299755287064671259004166257529747557148376553703215518186424270829846497551607669304083617796661844942219418317656351824306147 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (75317065716793270299755287064671259004166257529747557148376553703215518186424270829846497551607669304083617796661844942219418317656351824306147 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanP6) / (13 : Rat)) = N3.frac (75317065716793270299755287064671259004166257529747557148376553703215518186424270829846497551607669304083617796661844942219418317656351824306147) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((13859538305095194947852346140848863733355167439113252017174519770782244497883554010739851915799358624049065181483380816323450686053737 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (75317065716793270299755287064671259004166257529747557148376553703215518186424270829846497551607669304083617796661844942219418317656351824306147 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanH0) - ((q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanP6) / (13 : Rat))) = N3.frac (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((13859538305095194947852346140848863733355167439113252017174519770782244497883554010739851915799358624049065181483380816323450686053737 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (75317065716793270299755287064671259004166257529747557148376553703215518186424270829846497551607669304083617796661844942219418317656351824306147 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (217816998164582383640977010468012856423729712431202290013669542369652818155417549003615352811556510529375257386198619314023047158564928381080930546123319974341 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanH0) + ((q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanP6) / (13 : Rat))) = N3.frac (217816998164582383640977010468012856423729712431202290013669542369652818155417549003615352811556510529375257386198619314023047158564928381080930546123319974341) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24460778197 : Int) * 1099511627776 - (97843112787 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G001082E0AtanUp - q11EdgeS003G001082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((217816998164582383640977010468012856423729712431202290013669542369652818155417549003615352811556510529375257386198619314023047158564928381080930546123319974341 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanH0) + ((q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G001082E0AtanUp - q11EdgeS003G001082E0AtanDown)) = N3.frac (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G001082E0AtanSeries.lo = N3.frac (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0fb5887314d867c
  have hBridge52 : q11EdgeS003G001082E0AtanSeries.hi = N3.frac (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8dc1bc10f6736642
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanH0) - ((q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanP6) / (13 : Rat))) = q11EdgeS003G001082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanH0) + ((q11EdgeS003G001082E0AtanDown * q11EdgeS003G001082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G001082E0AtanUp - q11EdgeS003G001082E0AtanDown)) = q11EdgeS003G001082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_050f3117f413708d : q11EdgeS003G001082E0AtanShifted.lo = N3.frac (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18a9d104da3a4975 : q11EdgeS003G001082E0AtanShifted.hi = N3.frac (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanShifted_exact : atanS q11EdgeS003G001082E0AtanReduced = q11EdgeS003G001082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082E0AtanReduced q11EdgeS003G001082E0AtanRatio q11EdgeS003G001082E0AtanIndex q11EdgeS003G001082E0AtanSeries q11EdgeS003G001082E0AtanShifted
    q11EdgeS003G001082E0AtanIndex_exact q11EdgeS003G001082E0AtanRatio_exact q11EdgeS003G001082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E0AtanSeries.lo = N3.frac (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0fb5887314d867c
  have hBridge5 : q11EdgeS003G001082E0AtanSeries.hi = N3.frac (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8dc1bc10f6736642
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G001082E0AtanSeries.lo) = N3.frac (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G001082E0AtanSeries.hi) = N3.frac (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G001082E0AtanShifted.lo = N3.frac (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_050f3117f413708d
  have hBridge17 : q11EdgeS003G001082E0AtanShifted.hi = N3.frac (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18a9d104da3a4975
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G001082E0AtanSeries.lo) = q11EdgeS003G001082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G001082E0AtanSeries.hi) = q11EdgeS003G001082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G001082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8230925fd8915ed7 : q11EdgeS003G001082E0AtanPositive.lo = N3.frac (69373638649020915850564508586392625633670069486710880930291998610406325743425807269763738339338511949255141056546359786486910067961291502290580471839629411649124336827156239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ed1a027b46e76a0 : q11EdgeS003G001082E0AtanPositive.hi = N3.frac (69373638649063646851521532350481337943820394793135187729917449549645003284516431085940168040733558415540658729288918751611638379403212001565158354153246443754092905163077873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082E0AtanPositive_exact : atanP q11EdgeS003G001082E0AtanMagnitude = q11EdgeS003G001082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082E0AtanMagnitude q11EdgeS003G001082E0AtanReduced q11EdgeS003G001082E0AtanShifted q11EdgeS003G001082E0AtanPositive
    q11EdgeS003G001082E0AtanReduced_exact q11EdgeS003G001082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E0AtanMagnitude = N3.frac (12025440181895960822161) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (1 : Int) * 1070117377850000000000 < (12025440181895960822161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10955322804045960822160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082E0AtanShifted.lo = N3.frac (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_050f3117f413708d
  have hBridge24 : q11EdgeS003G001082E0AtanShifted.hi = N3.frac (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18a9d104da3a4975
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (217816998166814433854452944913450698443031826339812537685674996742517115381549689796871485229942529393065654145577895569774852893935173683691621670117317450181 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (69373638649020915850564508586392625633670069486710880930291998610406325743425807269763738339338511949255141056546359786486910067961291502290580471839629411649124336827156239 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082E0AtanShifted.hi) = N3.frac (69373638649020915850564508586392625633670069486710880930291998610406325743425807269763738339338511949255141056546359786486910067961291502290580471839629411649124336827156239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (217816998164574098763748163208279883342152598592711831725341270138366496734510195296614846141765227414644580542575170116065414355621284245065988347422646298171 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (69373638649063646851521532350481337943820394793135187729917449549645003284516431085940168040733558415540658729288918751611638379403212001565158354153246443754092905163077873 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082E0AtanShifted.lo) = N3.frac (69373638649063646851521532350481337943820394793135187729917449549645003284516431085940168040733558415540658729288918751611638379403212001565158354153246443754092905163077873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082E0AtanPositive.lo = N3.frac (69373638649020915850564508586392625633670069486710880930291998610406325743425807269763738339338511949255141056546359786486910067961291502290580471839629411649124336827156239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8230925fd8915ed7
  have hBridge46 : q11EdgeS003G001082E0AtanPositive.hi = N3.frac (69373638649063646851521532350481337943820394793135187729917449549645003284516431085940168040733558415540658729288918751611638379403212001565158354153246443754092905163077873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ed1a027b46e76a0
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (69373638649020915850564508586392625633670069486710880930291998610406325743425807269763738339338511949255141056546359786486910067961291502290580471839629411649124336827156239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (69373638649020915850564508586392625633670069486710880930291998610406325743425807269763738339338511949255141056546359786486910067961291502290580471839629411649124336827156239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082E0AtanShifted.hi) = q11EdgeS003G001082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (69373638649063646851521532350481337943820394793135187729917449549645003284516431085940168040733558415540658729288918751611638379403212001565158354153246443754092905163077873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (69373638649063646851521532350481337943820394793135187729917449549645003284516431085940168040733558415540658729288918751611638379403212001565158354153246443754092905163077873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082E0AtanShifted.lo) = q11EdgeS003G001082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082E0AtanValue_exact : atanI q11EdgeS003G001082E0AtanArgument = q11EdgeS003G001082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082E0AtanArgument q11EdgeS003G001082E0AtanMagnitude q11EdgeS003G001082E0AtanPositive q11EdgeS003G001082E0AtanValue
    q11EdgeS003G001082E0AtanMagnitude_exact q11EdgeS003G001082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E0AtanArgument = N3.frac (12025440181895960822161) (1070117377850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1070117377850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070117377849999999999 rfl
  have hInt7 : (0 : Int) * 1070117377850000000000 ≤ (12025440181895960822161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025440181895960822161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082E0AtanPositive.lo = N3.frac (69373638649020915850564508586392625633670069486710880930291998610406325743425807269763738339338511949255141056546359786486910067961291502290580471839629411649124336827156239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8230925fd8915ed7
  have hBridge10 : q11EdgeS003G001082E0AtanPositive.hi = N3.frac (69373638649063646851521532350481337943820394793135187729917449549645003284516431085940168040733558415540658729288918751611638379403212001565158354153246443754092905163077873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ed1a027b46e76a0
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1629522760752 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (69373638649020915850564508586392625633670069486710880930291998610406325743425807269763738339338511949255141056546359786486910067961291502290580471839629411649124336827156239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29195319183557401097809420393657224345596776595434545382780398736104275522718046017514151894695444156906193846119960370130693104109773068316804713852122549843059503964094464 rfl
  have hInt13 : (69373638649020915850564508586392625633670069486710880930291998610406325743425807269763738339338511949255141056546359786486910067961291502290580471839629411649124336827156239 : Int) * 1099511627776 < ((1629522760752 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17614166509357427643379192270977443531101204662981281106830667827670437765868800117316610425564985290351485736904148645301113664496388052345793230675954250156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS003G001082E0AtanPositive.lo) = N3.frac (1629522760752) 1099511627776 := root129_rdn_cert (1629522760752 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1629522760754 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (69373638649063646851521532350481337943820394793135187729917449549645003284516431085940168040733558415540658729288918751611638379403212001565158354153246443754092905163077873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29369065909397585030115493130176101391414354725623348213515745554454480689550421267584547743181255441634788199047891937956780176477366505586230669336088018188546876477800447 rfl
  have hInt17 : (69373638649063646851521532350481337943820394793135187729917449549645003284516431085940168040733558415540658729288918751611638379403212001565158354153246443754092905163077873 : Int) * 1099511627776 ≤ (1629522760754 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17440419783517243711073119534458566485283626532792478276095321009320232599036424867246214577079174005622891383976217077475026592128794615076367275191988781811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS003G001082E0AtanPositive.hi) = N3.frac (1629522760754) 1099511627776 := root129_rup_cert (1629522760754 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082E0AtanValue.lo = N3.frac (101845172547) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G001082E0AtanValue.hi = N3.frac (814761380377) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1629522760752 : Int) * 68719476736 = (101845172547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082E0AtanPositive.lo) = q11EdgeS003G001082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1629522760754 : Int) * 549755813888 = (814761380377 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082E0AtanPositive.hi) = q11EdgeS003G001082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082E0 : EV := ⟨⟨((193220705 : Rat) / 17179869184), ((12366125497 : Rat) / 1099511627776)⟩, ⟨((1919381114213 : Rat) / 2199023255552), ((59980659829 : Rat) / 68719476736)⟩, ⟨((101845172547 : Rat) / 68719476736), ((814761380377 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G001082E0AtU_exact : edge q11EdgeS003G001082E0U q11EdgeS003G001082Y = q11EdgeS003G001082E0 := by
  refine q11Edge082_exact q11EdgeS003G001082E0U q11EdgeS003G001082Y q11EdgeS003G001082E0LogArgument q11EdgeS003G001082E0AtanArgument q11EdgeS003G001082E0LogValue q11EdgeS003G001082E0AtanValue q11EdgeS003G001082E0
    q11EdgeS003G001082E0LogArgument_exact q11EdgeS003G001082E0AtanArgument_exact q11EdgeS003G001082E0LogValue_exact q11EdgeS003G001082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082E0U = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge5 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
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
  have hInt17 : 0 < (5043673888841805445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5043673888841805444999 rfl
  have hInt18 : (0 : Int) * 5043673888841805445000 ≤ (12025440181895960822161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025440181895960822161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082E0LogValue.lo = N3.frac (1919381114213) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G001082E0LogValue.hi = N3.frac (59980659829) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1919381114213 : Int) * (2199023255552 : Int) = (1919381114213 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.lo) = N3.frac (1919381114213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (59980659829 : Int) * (68719476736 : Int) = (59980659829 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.hi) = N3.frac (59980659829) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082E0AtanValue.lo = N3.frac (101845172547) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G001082E0AtanValue.hi = N3.frac (814761380377) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1919381114213 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-279642141339 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.lo) - (1 : Rat)) = N3.frac (-279642141339) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12025440181895960822161 : Int) * (-279642141339 : Int) * (11091156174983523176381300080640000 : Int) = (-3362819843009440145223953005413579 : Int) * 5043673888841805445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3362819843009440145223953005413579) (11091156174983523176381300080640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (14636766489368036286398464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (101845172547 : Int) * (14636766489368036286398464 : Int) = (4602461528406944505234375 : Int) * 1008734777768361089 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082E0AtanValue.lo) = N3.frac (4602461528406944505234375) (14636766489368036286398464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (14636766489368036286398464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11091156174983523176381300080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3362819843009440145223953005413579 : Int) * 14636766489368036286398464 + (4602461528406944505234375 : Int) * 11091156174983523176381300080640000) * (11091156174983523176381300080640000 : Int) = (124741404756206123062446994586421 : Int) * 11091156174983523176381300080640000 * 14636766489368036286398464 := rfl
  have hBridge57 : ((q11EdgeS003G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082E0AtanValue.lo)) = N3.frac (124741404756206123062446994586421) (11091156174983523176381300080640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((59980659829 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-8738816907 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.hi) - (1 : Rat)) = N3.frac (-8738816907) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346598630468235099261915627520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12025440181895960822161 : Int) * (-8738816907 : Int) * (346598630468235099261915627520000 : Int) = (-105088119975669577747710167076027 : Int) * 5043673888841805445000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.hi) - (1 : Rat))) = N3.frac (-105088119975669577747710167076027) (346598630468235099261915627520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (814761380377 : Int) * (4332482880852938740773945344 : Int) = (1362328612410127631952265625 : Int) * 1008734777768361089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082E0AtanValue.hi) = N3.frac (1362328612410127631952265625) (4332482880852938740773945344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346598630468235099261915627520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346598630468235099261915627520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-105088119975669577747710167076027 : Int) * 4332482880852938740773945344 + (1362328612410127631952265625 : Int) * 346598630468235099261915627520000) * (346598630468235099261915627520000 : Int) = (3898169017140632808471082923973 : Int) * 346598630468235099261915627520000 * 4332482880852938740773945344 := rfl
  have hBridge77 : ((q11EdgeS003G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082E0AtanValue.hi)) = N3.frac (3898169017140632808471082923973) (346598630468235099261915627520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11091156174983523176381300080640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (12366125120 : Int) * 11091156174983523176381300080640000 ≤ (124741404756206123062446994586421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9254201269018283489974483939229696 rfl
  have hInt80 : (124741404756206123062446994586421 : Int) * 1099511627776 < ((12366125120 : Int)+1) * 11091156174983523176381300080640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1836954905965239686406816141410303 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082E0AtanValue.lo))) = N3.frac (12366125120) 1099511627776 := root129_rdn_cert (12366125120 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346598630468235099261915627520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((12366125497 : Int)-1) * 346598630468235099261915627520000 < (3898169017140632808471082923973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270342745247885204287119633154047 rfl
  have hInt84 : (3898169017140632808471082923973 : Int) * 1099511627776 ≤ (12366125497 : Int) * 346598630468235099261915627520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76255885220349894974795994365952 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082E0AtanValue.hi))) = N3.frac (12366125497) 1099511627776 := root129_rup_cert (12366125497 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082E0.g.lo = N3.frac (193220705) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12366125120 : Int) * 17179869184 = (193220705 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082E0AtanValue.lo))) = q11EdgeS003G001082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082E0.g.hi = N3.frac (12366125497) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12366125497 : Int) * 1099511627776 = (12366125497 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082E0AtanValue.hi))) = q11EdgeS003G001082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082E0.l.lo = N3.frac (1919381114213) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1919381114213 : Int) * 2199023255552 = (1919381114213 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.lo) = q11EdgeS003G001082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082E0.l.hi = N3.frac (59980659829) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (59980659829 : Int) * 68719476736 = (59980659829 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082E0LogValue.hi) = q11EdgeS003G001082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082E0.a.lo = N3.frac (101845172547) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (101845172547 : Int) * 68719476736 = (101845172547 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G001082E0AtanValue.lo = q11EdgeS003G001082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082E0.a.hi = N3.frac (814761380377) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (814761380377 : Int) * 549755813888 = (814761380377 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G001082E0AtanValue.hi = q11EdgeS003G001082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082E0_exact : edge (q11EdgeS003G001082X) q11EdgeS003G001082Y = q11EdgeS003G001082E0 := by
  rw [q11EdgeS003G001082E0U_exact]
  exact q11EdgeS003G001082E0AtU_exact

end Li2Lean.P0.Q11Data
end
