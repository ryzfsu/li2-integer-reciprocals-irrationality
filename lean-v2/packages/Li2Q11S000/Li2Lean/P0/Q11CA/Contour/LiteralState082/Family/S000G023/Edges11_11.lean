/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G023.Coordinates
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
def q11EdgeS000G023082F02U : Rat := ((6133954444183715584981 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082F02LogArgument : Rat := ((37628059690743820367091905627292911032770361 : Rat) / 1563515617557413544393917181292284025000000)
def q11EdgeS000G023082F02AtanArgument : Rat := ((6133954444183715584981 : Rat) / 51600071925000000000)
theorem q11EdgeS000G023082F02U_exact : q11EdgeS000G023082X + frequencyEdge 2 = q11EdgeS000G023082F02U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 2 + (5 : Int) * 1250406181029753845000) * (1250406181029753845000 : Int) = (6133954444183715584981 : Int) * 1250406181029753845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G023082X + frequencyEdge 2) = N3.frac (6133954444183715584981) (1250406181029753845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082F02U = N3.frac (6133954444183715584981) (1250406181029753845000) := rfl
  have hInt9 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6133954444183715584981 : Int) * 1250406181029753845000 = (6133954444183715584981 : Int) * 1250406181029753845000 := rfl
  have hBridge12 : (q11EdgeS000G023082X + frequencyEdge 2) = q11EdgeS000G023082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082F02LogArgument_exact : q11EdgeS000G023082F02U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082F02LogArgument := by
  have hBridge1 : q11EdgeS000G023082F02U = N3.frac (6133954444183715584981) (1250406181029753845000) := rfl
  have hInt2 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6133954444183715584981 : Int) * (6133954444183715584981 : Int) * (1563515617557413544393917181292284025000000 : Int) = (37625397123321155193886280627292911032770361 : Int) * 1250406181029753845000 * 1250406181029753845000 := rfl
  have hBridge6 : (q11EdgeS000G023082F02U * q11EdgeS000G023082F02U) = N3.frac (37625397123321155193886280627292911032770361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02U ^ 2) = (q11EdgeS000G023082F02U * q11EdgeS000G023082F02U) := pow_two q11EdgeS000G023082F02U
  have hBridge8 : (q11EdgeS000G023082F02U ^ 2) = N3.frac (37625397123321155193886280627292911032770361) (1563515617557413544393917181292284025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt10 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10320014385000000 : Int) * (10320014385000000 : Int) * (62540624702296541775756687251691361 : Int) = (106502696906606928225000000000000 : Int) * 250081236205950769 * 250081236205950769 := rfl
  have hBridge14 : (q11EdgeS000G023082Y * q11EdgeS000G023082Y) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G023082Y ^ 2) = (q11EdgeS000G023082Y * q11EdgeS000G023082Y) := pow_two q11EdgeS000G023082Y
  have hBridge16 : (q11EdgeS000G023082Y ^ 2) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := hBridge15.trans hBridge14
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37625397123321155193886280627292911032770361 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 1563515617557413544393917181292284025000000) * (1563515617557413544393917181292284025000000 : Int) = (37628059690743820367091905627292911032770361 : Int) * 1563515617557413544393917181292284025000000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082F02U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (37628059690743820367091905627292911032770361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082F02LogArgument = N3.frac (37628059690743820367091905627292911032770361) (1563515617557413544393917181292284025000000) := rfl
  have hInt23 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37628059690743820367091905627292911032770361 : Int) * 1563515617557413544393917181292284025000000 = (37628059690743820367091905627292911032770361 : Int) * 1563515617557413544393917181292284025000000 := rfl
  have hBridge26 : ((q11EdgeS000G023082F02U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082F02AtanArgument_exact : q11EdgeS000G023082F02U / q11EdgeS000G023082Y = q11EdgeS000G023082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G023082F02U = N3.frac (6133954444183715584981) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6133954444183715584981 : Int) * 250081236205950769 * (51600071925000000000 : Int) = (6133954444183715584981 : Int) * 1250406181029753845000 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082F02U / q11EdgeS000G023082Y) = N3.frac (6133954444183715584981) (51600071925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082F02AtanArgument = N3.frac (6133954444183715584981) (51600071925000000000) := rfl
  have hInt10 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6133954444183715584981 : Int) * 51600071925000000000 = (6133954444183715584981 : Int) * 51600071925000000000 := rfl
  have hBridge13 : (q11EdgeS000G023082F02U / q11EdgeS000G023082Y) = q11EdgeS000G023082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082F02LogK : Int := 5
def q11EdgeS000G023082F02LogDown : Rat := ((51682018385 : Rat) / 68719476736)
def q11EdgeS000G023082F02LogUp : Rat := ((826912294161 : Rat) / 1099511627776)
def q11EdgeS000G023082F02LogY : Rat := ((-17037458351 : Rat) / 120401495121)
theorem q11EdgeS000G023082F02LogK_exact : logRed q11EdgeS000G023082F02LogArgument = q11EdgeS000G023082F02LogK := by
  have hBridge1 : q11EdgeS000G023082F02LogArgument = N3.frac (37628059690743820367091905627292911032770361) (1563515617557413544393917181292284025000000) := rfl
  have hInt2 : (1563515617557413544393917181292284025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (118798413782114178215453090179746023663241 : Int) * 37628059690743820367091905627292911032770361 + (-2859040072744862113854254147282004335183918 : Int) * 1563515617557413544393917181292284025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082F02LogArgument.num = (37628059690743820367091905627292911032770361 : Int) ∧ q11EdgeS000G023082F02LogArgument.den = (1563515617557413544393917181292284025000000 : Nat) := N3.canonical hInt2 (118798413782114178215453090179746023663241) (-2859040072744862113854254147282004335183918) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37628059690743820367091905627292911032770361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37628059690743820367091905627292911032770361 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37628059690743820367091905627292911032770361 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563515617557413544393917181292284025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563515617557413544393917181292284025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563515617557413544393917181292284025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25016249880918616710302674900676544400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37628059690743820367091905627292911032770361 : Int) * 1 * (25016249880918616710302674900676544400000000 : Int) = (37628059690743820367091905627292911032770361 : Int) * 1563515617557413544393917181292284025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082F02LogArgument / pow2z (4 : Int)) = N3.frac (37628059690743820367091905627292911032770361) (25016249880918616710302674900676544400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25016249880918616710302674900676544400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25016249880918616710302674900676544399999999 rfl
  have hInt41 : (4 : Int) * 25016249880918616710302674900676544400000000 < (37628059690743820367091905627292911032770361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12819179548556994260065017279172555498311082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G023082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G023082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37628059690743820367091905627292911032770361 : Int) - (Nat.log2 1563515617557413544393917181292284025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G023082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G023082F02LogDown_exact : rdn (q11EdgeS000G023082F02LogArgument / pow2z q11EdgeS000G023082F02LogK) = q11EdgeS000G023082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G023082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G023082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F02LogArgument = N3.frac (37628059690743820367091905627292911032770361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50032499761837233420605349801353088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37628059690743820367091905627292911032770361 : Int) * 1 * (50032499761837233420605349801353088800000000 : Int) = (37628059690743820367091905627292911032770361 : Int) * 1563515617557413544393917181292284025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F02LogArgument / pow2z q11EdgeS000G023082F02LogK) = N3.frac (37628059690743820367091905627292911032770361) (50032499761837233420605349801353088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50032499761837233420605349801353088800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826912294160 : Int) * 50032499761837233420605349801353088800000000 ≤ (37628059690743820367091905627292911032770361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1748787693968999452420050176687493917147136 rfl
  have hInt18 : (37628059690743820367091905627292911032770361 : Int) * 1099511627776 < ((826912294160 : Int)+1) * 50032499761837233420605349801353088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48283712067868233968185299624665594882852863 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082F02LogArgument / pow2z q11EdgeS000G023082F02LogK)) = N3.frac (826912294160) 1099511627776 := root129_rdn_cert (826912294160 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082F02LogDown = N3.frac (51682018385) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826912294160 : Int) * 68719476736 = (51682018385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082F02LogArgument / pow2z q11EdgeS000G023082F02LogK)) = q11EdgeS000G023082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082F02LogUp_exact : rup (q11EdgeS000G023082F02LogArgument / pow2z q11EdgeS000G023082F02LogK) = q11EdgeS000G023082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G023082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G023082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F02LogArgument = N3.frac (37628059690743820367091905627292911032770361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50032499761837233420605349801353088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37628059690743820367091905627292911032770361 : Int) * 1 * (50032499761837233420605349801353088800000000 : Int) = (37628059690743820367091905627292911032770361 : Int) * 1563515617557413544393917181292284025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F02LogArgument / pow2z q11EdgeS000G023082F02LogK) = N3.frac (37628059690743820367091905627292911032770361) (50032499761837233420605349801353088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50032499761837233420605349801353088800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826912294161 : Int)-1) * 50032499761837233420605349801353088800000000 < (37628059690743820367091905627292911032770361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1748787693968999452420050176687493917147135 rfl
  have hInt18 : (37628059690743820367091905627292911032770361 : Int) * 1099511627776 ≤ (826912294161 : Int) * 50032499761837233420605349801353088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48283712067868233968185299624665594882852864 rfl
  have hBridge19 : (rup (q11EdgeS000G023082F02LogArgument / pow2z q11EdgeS000G023082F02LogK)) = N3.frac (826912294161) 1099511627776 := root129_rup_cert (826912294161 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082F02LogUp = N3.frac (826912294161) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826912294161 : Int) * 1099511627776 = (826912294161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082F02LogArgument / pow2z q11EdgeS000G023082F02LogK)) = q11EdgeS000G023082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082F02LogY_exact : logCoordinate q11EdgeS000G023082F02LogDown = q11EdgeS000G023082F02LogY := by
  have hBridge1 : q11EdgeS000G023082F02LogDown = N3.frac (51682018385) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((51682018385 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-17037458351 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082F02LogDown - (1 : Rat)) = N3.frac (-17037458351) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((51682018385 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (120401495121 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082F02LogDown + (1 : Rat)) = N3.frac (120401495121) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17037458351 : Int) * 68719476736 * (120401495121 : Int) = (-17037458351 : Int) * 68719476736 * (120401495121 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082F02LogDown - (1 : Rat)) / (q11EdgeS000G023082F02LogDown + (1 : Rat))) = N3.frac (-17037458351) (120401495121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082F02LogDown = ((q11EdgeS000G023082F02LogDown - (1 : Rat)) / (q11EdgeS000G023082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082F02LogDown = N3.frac (-17037458351) (120401495121) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt23 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17037458351 : Int) * 120401495121 = (-17037458351 : Int) * 120401495121 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082F02LogDown = q11EdgeS000G023082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082F02LogH0 : Rat := ((82714657765808862322746543790697001673653659475663755841264833998768498607159706515898342452268842975283304823684 : Rat) / 82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795)
def q11EdgeS000G023082F02LogH1 : Rat := ((1912206521330450943100384006475180682954916955687924548982248211350140941559575931568704089 : Rat) / 5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995)
def q11EdgeS000G023082F02LogH2 : Rat := ((79327771782172420157798848515239224392574924076734151216318362478624 : Rat) / 390958585198845312212500015986719791283160133412227032196292207829195)
def q11EdgeS000G023082F02LogH3 : Rat := ((782743807106241450986400627263300777283228157 : Rat) / 5393826717869407963367409600442847199411231279)
def q11EdgeS000G023082F02LogH4 : Rat := ((6002747969801947837180 : Rat) / 53153906767031351617017)
def q11EdgeS000G023082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082F02LogP1 : Rat := ((290274987062059639201 : Rat) / 14496520027372186804641)
def q11EdgeS000G023082F02LogP2 : Rat := ((84259568113878890928441329591758295918401 : Rat) / 210149092904002907663665309108162877899138881)
def q11EdgeS000G023082F02LogP3 : Rat := ((24458445044110927980207132929139455478617247803681556996837601 : Rat) / 3046430534016976458798701423273141230777871169445924926204874346721)
def q11EdgeS000G023082F02LogP4 : Rat := ((7099674818737396320867572488586177699071741290606031678468880778107845616050396801 : Rat) / 44162641248375245238979469266320904015339087462340687019675894740982484191492001325932161)
def q11EdgeS000G023082F02LogP5 : Rat := ((2060858016153828331148950322885096755920111493798093684698966964369959951992692961154613787102944596001 : Rat) / 640204613318724776148641883019472498753141838497297899090387956886174396497273627371867830711697173173325959201)
def q11EdgeS000G023082F02LogP6 : Rat := ((598215533975794413751488465985113070146574094953169905035577577709934132361417510297632828198955650270019495659514767435201 : Rat) / 9280738998590960360887402150970455342043491977039986297078591486375173652347859510878204238548938536634773805541694033236356523451841)
theorem q11EdgeS000G023082F02LogH6_exact : hsum (q11EdgeS000G023082F02LogY ^ 2) 6 0 = q11EdgeS000G023082F02LogH6 := by
  have hBridge1 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt2 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge6 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge8 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082F02LogH5_exact : hsum (q11EdgeS000G023082F02LogY ^ 2) 5 1 = q11EdgeS000G023082F02LogH5 := by
  have hBridge1 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt2 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge6 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge8 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290274987062059639201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14496520027372186804641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH6)) = q11EdgeS000G023082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F02LogY ^ 2) 5 0 q11EdgeS000G023082F02LogH6 q11EdgeS000G023082F02LogH5 q11EdgeS000G023082F02LogH6_exact hBridge32
theorem q11EdgeS000G023082F02LogH4_exact : hsum (q11EdgeS000G023082F02LogY ^ 2) 4 2 = q11EdgeS000G023082F02LogH4 := by
  have hBridge1 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt2 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge6 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge8 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F02LogH4 = N3.frac (6002747969801947837180) (53153906767031351617017) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159461720301094054851051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290274987062059639201 : Int) * (1 : Int) * (159461720301094054851051 : Int) = (290274987062059639201 : Int) * 14496520027372186804641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH5) = N3.frac (290274987062059639201) (159461720301094054851051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159461720301094054851051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53153906767031351617017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159461720301094054851051 + (290274987062059639201 : Int) * 9) * (53153906767031351617017 : Int) = (6002747969801947837180 : Int) * 9 * 159461720301094054851051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH5)) = N3.frac (6002747969801947837180) (53153906767031351617017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53153906767031351617017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53153906767031351617017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6002747969801947837180 : Int) * 53153906767031351617017 = (6002747969801947837180 : Int) * 53153906767031351617017 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH5)) = q11EdgeS000G023082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F02LogY ^ 2) 4 1 q11EdgeS000G023082F02LogH5 q11EdgeS000G023082F02LogH4 q11EdgeS000G023082F02LogH5_exact hBridge32
theorem q11EdgeS000G023082F02LogH3_exact : hsum (q11EdgeS000G023082F02LogY ^ 2) 3 3 = q11EdgeS000G023082F02LogH3 := by
  have hBridge1 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt2 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge6 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge8 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F02LogH3 = N3.frac (782743807106241450986400627263300777283228157) (5393826717869407963367409600442847199411231279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F02LogH4 = N3.frac (6002747969801947837180) (53153906767031351617017) := rfl
  have hInt19 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53153906767031351617017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (770546673981343994766772800063263885630175897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290274987062059639201 : Int) * (6002747969801947837180 : Int) * (770546673981343994766772800063263885630175897 : Int) = (1742447589271065174232546742862413093293180 : Int) * 14496520027372186804641 * 53153906767031351617017 := rfl
  have hBridge23 : ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH4) = N3.frac (1742447589271065174232546742862413093293180) (770546673981343994766772800063263885630175897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (770546673981343994766772800063263885630175897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5393826717869407963367409600442847199411231279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 770546673981343994766772800063263885630175897 + (1742447589271065174232546742862413093293180 : Int) * 7) * (5393826717869407963367409600442847199411231279 : Int) = (782743807106241450986400627263300777283228157 : Int) * 7 * 770546673981343994766772800063263885630175897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH4)) = N3.frac (782743807106241450986400627263300777283228157) (5393826717869407963367409600442847199411231279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5393826717869407963367409600442847199411231279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5393826717869407963367409600442847199411231279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (782743807106241450986400627263300777283228157 : Int) * 5393826717869407963367409600442847199411231279 = (782743807106241450986400627263300777283228157 : Int) * 5393826717869407963367409600442847199411231279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH4)) = q11EdgeS000G023082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F02LogY ^ 2) 3 2 q11EdgeS000G023082F02LogH4 q11EdgeS000G023082F02LogH3 q11EdgeS000G023082F02LogH4_exact hBridge32
theorem q11EdgeS000G023082F02LogH2_exact : hsum (q11EdgeS000G023082F02LogY ^ 2) 2 4 = q11EdgeS000G023082F02LogH2 := by
  have hBridge1 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt2 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge6 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge8 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F02LogH2 = N3.frac (79327771782172420157798848515239224392574924076734151216318362478624) (390958585198845312212500015986719791283160133412227032196292207829195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F02LogH3 = N3.frac (782743807106241450986400627263300777283228157) (5393826717869407963367409600442847199411231279) := rfl
  have hInt19 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5393826717869407963367409600442847199411231279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78191717039769062442500003197343958256632026682445406439258441565839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290274987062059639201 : Int) * (782743807106241450986400627263300777283228157 : Int) * (78191717039769062442500003197343958256632026682445406439258441565839 : Int) = (227210948480671543059769063579053227188579478857748955411984182557 : Int) * 14496520027372186804641 * 5393826717869407963367409600442847199411231279 := rfl
  have hBridge23 : ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH3) = N3.frac (227210948480671543059769063579053227188579478857748955411984182557) (78191717039769062442500003197343958256632026682445406439258441565839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78191717039769062442500003197343958256632026682445406439258441565839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (390958585198845312212500015986719791283160133412227032196292207829195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78191717039769062442500003197343958256632026682445406439258441565839 + (227210948480671543059769063579053227188579478857748955411984182557 : Int) * 5) * (390958585198845312212500015986719791283160133412227032196292207829195 : Int) = (79327771782172420157798848515239224392574924076734151216318362478624 : Int) * 5 * 78191717039769062442500003197343958256632026682445406439258441565839 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH3)) = N3.frac (79327771782172420157798848515239224392574924076734151216318362478624) (390958585198845312212500015986719791283160133412227032196292207829195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390958585198845312212500015986719791283160133412227032196292207829195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390958585198845312212500015986719791283160133412227032196292207829195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79327771782172420157798848515239224392574924076734151216318362478624 : Int) * 390958585198845312212500015986719791283160133412227032196292207829195 = (79327771782172420157798848515239224392574924076734151216318362478624 : Int) * 390958585198845312212500015986719791283160133412227032196292207829195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH3)) = q11EdgeS000G023082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F02LogY ^ 2) 2 3 q11EdgeS000G023082F02LogH3 q11EdgeS000G023082F02LogH2 q11EdgeS000G023082F02LogH3_exact hBridge32
theorem q11EdgeS000G023082F02LogH1_exact : hsum (q11EdgeS000G023082F02LogY ^ 2) 1 5 = q11EdgeS000G023082F02LogH1 := by
  have hBridge1 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt2 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge6 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge8 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F02LogH1 = N3.frac (1912206521330450943100384006475180682954916955687924548982248211350140941559575931568704089) (5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F02LogH2 = N3.frac (79327771782172420157798848515239224392574924076734151216318362478624) (390958585198845312212500015986719791283160133412227032196292207829195) := rfl
  have hInt19 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (390958585198845312212500015986719791283160133412227032196292207829195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290274987062059639201 : Int) * (79327771782172420157798848515239224392574924076734151216318362478624 : Int) * (5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 : Int) = (23026867927732118988484487860342011187633769798906270918334936319223562256862541514939424 : Int) * 14496520027372186804641 * 390958585198845312212500015986719791283160133412227032196292207829195 := rfl
  have hBridge23 : ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH2) = N3.frac (23026867927732118988484487860342011187633769798906270918334936319223562256862541514939424) (5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 + (23026867927732118988484487860342011187633769798906270918334936319223562256862541514939424 : Int) * 3) * (5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 : Int) = (1912206521330450943100384006475180682954916955687924548982248211350140941559575931568704089 : Int) * 3 * 5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH2)) = N3.frac (1912206521330450943100384006475180682954916955687924548982248211350140941559575931568704089) (5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1912206521330450943100384006475180682954916955687924548982248211350140941559575931568704089 : Int) * 5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 = (1912206521330450943100384006475180682954916955687924548982248211350140941559575931568704089 : Int) * 5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH2)) = q11EdgeS000G023082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F02LogY ^ 2) 1 4 q11EdgeS000G023082F02LogH2 q11EdgeS000G023082F02LogH1 q11EdgeS000G023082F02LogH2_exact hBridge32
theorem q11EdgeS000G023082F02LogH0_exact : hsum (q11EdgeS000G023082F02LogY ^ 2) 0 6 = q11EdgeS000G023082F02LogH0 := by
  have hBridge1 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt2 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge6 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge8 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F02LogH0 = N3.frac (82714657765808862322746543790697001673653659475663755841264833998768498607159706515898342452268842975283304823684) (82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F02LogH1 = N3.frac (1912206521330450943100384006475180682954916955687924548982248211350140941559575931568704089) (5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995) := rfl
  have hInt19 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (290274987062059639201 : Int) * (1912206521330450943100384006475180682954916955687924548982248211350140941559575931568704089 : Int) * (82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 : Int) = (555065723239182717004168803198031000333790201843858791331712865042784390009591003175304177601039084706473392889 : Int) * 14496520027372186804641 * 5667538960208156472335698555844516015301849557667054834191739825092752137908140170161293995 := rfl
  have hBridge23 : ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH1) = N3.frac (555065723239182717004168803198031000333790201843858791331712865042784390009591003175304177601039084706473392889) (82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 + (555065723239182717004168803198031000333790201843858791331712865042784390009591003175304177601039084706473392889 : Int) * 1) * (82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 : Int) = (82714657765808862322746543790697001673653659475663755841264833998768498607159706515898342452268842975283304823684 : Int) * 1 * 82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH1)) = N3.frac (82714657765808862322746543790697001673653659475663755841264833998768498607159706515898342452268842975283304823684) (82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82714657765808862322746543790697001673653659475663755841264833998768498607159706515898342452268842975283304823684 : Int) * 82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 = (82714657765808862322746543790697001673653659475663755841264833998768498607159706515898342452268842975283304823684 : Int) * 82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082F02LogY ^ 2) * q11EdgeS000G023082F02LogH1)) = q11EdgeS000G023082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F02LogY ^ 2) 0 5 q11EdgeS000G023082F02LogH1 q11EdgeS000G023082F02LogH0 q11EdgeS000G023082F02LogH1_exact hBridge32
theorem q11EdgeS000G023082F02LogP0_exact : (q11EdgeS000G023082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082F02LogP0 := by
  have hBridge1 : q11EdgeS000G023082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082F02LogP1_exact : (q11EdgeS000G023082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082F02LogP1 := by
  have hBridge1 : q11EdgeS000G023082F02LogP1 = N3.frac (290274987062059639201) (14496520027372186804641) := rfl
  have hBridge2 : q11EdgeS000G023082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt4 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge8 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge10 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (290274987062059639201 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 1 * 14496520027372186804641 := rfl
  have hBridge15 : (q11EdgeS000G023082F02LogP0 * (q11EdgeS000G023082F02LogY ^ 2)) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (290274987062059639201 : Int) * 14496520027372186804641 = (290274987062059639201 : Int) * 14496520027372186804641 := rfl
  have hBridge19 : (q11EdgeS000G023082F02LogP0 * (q11EdgeS000G023082F02LogY ^ 2)) = q11EdgeS000G023082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F02LogY ^ 2) 0 q11EdgeS000G023082F02LogP0 q11EdgeS000G023082F02LogP1 q11EdgeS000G023082F02LogP0_exact hBridge19
theorem q11EdgeS000G023082F02LogP2_exact : (q11EdgeS000G023082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082F02LogP2 := by
  have hBridge1 : q11EdgeS000G023082F02LogP2 = N3.frac (84259568113878890928441329591758295918401) (210149092904002907663665309108162877899138881) := rfl
  have hBridge2 : q11EdgeS000G023082F02LogP1 = N3.frac (290274987062059639201) (14496520027372186804641) := rfl
  have hBridge3 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt4 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge8 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge10 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge9.trans hBridge8
  have hInt11 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210149092904002907663665309108162877899138881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (290274987062059639201 : Int) * (290274987062059639201 : Int) * (210149092904002907663665309108162877899138881 : Int) = (84259568113878890928441329591758295918401 : Int) * 14496520027372186804641 * 14496520027372186804641 := rfl
  have hBridge15 : (q11EdgeS000G023082F02LogP1 * (q11EdgeS000G023082F02LogY ^ 2)) = N3.frac (84259568113878890928441329591758295918401) (210149092904002907663665309108162877899138881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210149092904002907663665309108162877899138881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210149092904002907663665309108162877899138881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84259568113878890928441329591758295918401 : Int) * 210149092904002907663665309108162877899138881 = (84259568113878890928441329591758295918401 : Int) * 210149092904002907663665309108162877899138881 := rfl
  have hBridge19 : (q11EdgeS000G023082F02LogP1 * (q11EdgeS000G023082F02LogY ^ 2)) = q11EdgeS000G023082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F02LogY ^ 2) 1 q11EdgeS000G023082F02LogP1 q11EdgeS000G023082F02LogP2 q11EdgeS000G023082F02LogP1_exact hBridge19
theorem q11EdgeS000G023082F02LogP3_exact : (q11EdgeS000G023082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082F02LogP3 := by
  have hBridge1 : q11EdgeS000G023082F02LogP3 = N3.frac (24458445044110927980207132929139455478617247803681556996837601) (3046430534016976458798701423273141230777871169445924926204874346721) := rfl
  have hBridge2 : q11EdgeS000G023082F02LogP2 = N3.frac (84259568113878890928441329591758295918401) (210149092904002907663665309108162877899138881) := rfl
  have hBridge3 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt4 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge8 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge10 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge9.trans hBridge8
  have hInt11 : (210149092904002907663665309108162877899138881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3046430534016976458798701423273141230777871169445924926204874346721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84259568113878890928441329591758295918401 : Int) * (290274987062059639201 : Int) * (3046430534016976458798701423273141230777871169445924926204874346721 : Int) = (24458445044110927980207132929139455478617247803681556996837601 : Int) * 210149092904002907663665309108162877899138881 * 14496520027372186804641 := rfl
  have hBridge15 : (q11EdgeS000G023082F02LogP2 * (q11EdgeS000G023082F02LogY ^ 2)) = N3.frac (24458445044110927980207132929139455478617247803681556996837601) (3046430534016976458798701423273141230777871169445924926204874346721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3046430534016976458798701423273141230777871169445924926204874346721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3046430534016976458798701423273141230777871169445924926204874346721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24458445044110927980207132929139455478617247803681556996837601 : Int) * 3046430534016976458798701423273141230777871169445924926204874346721 = (24458445044110927980207132929139455478617247803681556996837601 : Int) * 3046430534016976458798701423273141230777871169445924926204874346721 := rfl
  have hBridge19 : (q11EdgeS000G023082F02LogP2 * (q11EdgeS000G023082F02LogY ^ 2)) = q11EdgeS000G023082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F02LogY ^ 2) 2 q11EdgeS000G023082F02LogP2 q11EdgeS000G023082F02LogP3 q11EdgeS000G023082F02LogP2_exact hBridge19
theorem q11EdgeS000G023082F02LogP4_exact : (q11EdgeS000G023082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082F02LogP4 := by
  have hBridge1 : q11EdgeS000G023082F02LogP4 = N3.frac (7099674818737396320867572488586177699071741290606031678468880778107845616050396801) (44162641248375245238979469266320904015339087462340687019675894740982484191492001325932161) := rfl
  have hBridge2 : q11EdgeS000G023082F02LogP3 = N3.frac (24458445044110927980207132929139455478617247803681556996837601) (3046430534016976458798701423273141230777871169445924926204874346721) := rfl
  have hBridge3 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt4 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge8 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge10 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge9.trans hBridge8
  have hInt11 : (3046430534016976458798701423273141230777871169445924926204874346721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44162641248375245238979469266320904015339087462340687019675894740982484191492001325932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24458445044110927980207132929139455478617247803681556996837601 : Int) * (290274987062059639201 : Int) * (44162641248375245238979469266320904015339087462340687019675894740982484191492001325932161 : Int) = (7099674818737396320867572488586177699071741290606031678468880778107845616050396801 : Int) * 3046430534016976458798701423273141230777871169445924926204874346721 * 14496520027372186804641 := rfl
  have hBridge15 : (q11EdgeS000G023082F02LogP3 * (q11EdgeS000G023082F02LogY ^ 2)) = N3.frac (7099674818737396320867572488586177699071741290606031678468880778107845616050396801) (44162641248375245238979469266320904015339087462340687019675894740982484191492001325932161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44162641248375245238979469266320904015339087462340687019675894740982484191492001325932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44162641248375245238979469266320904015339087462340687019675894740982484191492001325932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7099674818737396320867572488586177699071741290606031678468880778107845616050396801 : Int) * 44162641248375245238979469266320904015339087462340687019675894740982484191492001325932161 = (7099674818737396320867572488586177699071741290606031678468880778107845616050396801 : Int) * 44162641248375245238979469266320904015339087462340687019675894740982484191492001325932161 := rfl
  have hBridge19 : (q11EdgeS000G023082F02LogP3 * (q11EdgeS000G023082F02LogY ^ 2)) = q11EdgeS000G023082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F02LogY ^ 2) 3 q11EdgeS000G023082F02LogP3 q11EdgeS000G023082F02LogP4 q11EdgeS000G023082F02LogP3_exact hBridge19
theorem q11EdgeS000G023082F02LogP5_exact : (q11EdgeS000G023082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082F02LogP5 := by
  have hBridge1 : q11EdgeS000G023082F02LogP5 = N3.frac (2060858016153828331148950322885096755920111493798093684698966964369959951992692961154613787102944596001) (640204613318724776148641883019472498753141838497297899090387956886174396497273627371867830711697173173325959201) := rfl
  have hBridge2 : q11EdgeS000G023082F02LogP4 = N3.frac (7099674818737396320867572488586177699071741290606031678468880778107845616050396801) (44162641248375245238979469266320904015339087462340687019675894740982484191492001325932161) := rfl
  have hBridge3 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt4 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge8 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge10 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge9.trans hBridge8
  have hInt11 : (44162641248375245238979469266320904015339087462340687019675894740982484191492001325932161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (640204613318724776148641883019472498753141838497297899090387956886174396497273627371867830711697173173325959201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7099674818737396320867572488586177699071741290606031678468880778107845616050396801 : Int) * (290274987062059639201 : Int) * (640204613318724776148641883019472498753141838497297899090387956886174396497273627371867830711697173173325959201 : Int) = (2060858016153828331148950322885096755920111493798093684698966964369959951992692961154613787102944596001 : Int) * 44162641248375245238979469266320904015339087462340687019675894740982484191492001325932161 * 14496520027372186804641 := rfl
  have hBridge15 : (q11EdgeS000G023082F02LogP4 * (q11EdgeS000G023082F02LogY ^ 2)) = N3.frac (2060858016153828331148950322885096755920111493798093684698966964369959951992692961154613787102944596001) (640204613318724776148641883019472498753141838497297899090387956886174396497273627371867830711697173173325959201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (640204613318724776148641883019472498753141838497297899090387956886174396497273627371867830711697173173325959201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (640204613318724776148641883019472498753141838497297899090387956886174396497273627371867830711697173173325959201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2060858016153828331148950322885096755920111493798093684698966964369959951992692961154613787102944596001 : Int) * 640204613318724776148641883019472498753141838497297899090387956886174396497273627371867830711697173173325959201 = (2060858016153828331148950322885096755920111493798093684698966964369959951992692961154613787102944596001 : Int) * 640204613318724776148641883019472498753141838497297899090387956886174396497273627371867830711697173173325959201 := rfl
  have hBridge19 : (q11EdgeS000G023082F02LogP4 * (q11EdgeS000G023082F02LogY ^ 2)) = q11EdgeS000G023082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F02LogY ^ 2) 4 q11EdgeS000G023082F02LogP4 q11EdgeS000G023082F02LogP5 q11EdgeS000G023082F02LogP4_exact hBridge19
theorem q11EdgeS000G023082F02LogP6_exact : (q11EdgeS000G023082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082F02LogP6 := by
  have hBridge1 : q11EdgeS000G023082F02LogP6 = N3.frac (598215533975794413751488465985113070146574094953169905035577577709934132361417510297632828198955650270019495659514767435201) (9280738998590960360887402150970455342043491977039986297078591486375173652347859510878204238548938536634773805541694033236356523451841) := rfl
  have hBridge2 : q11EdgeS000G023082F02LogP5 = N3.frac (2060858016153828331148950322885096755920111493798093684698966964369959951992692961154613787102944596001) (640204613318724776148641883019472498753141838497297899090387956886174396497273627371867830711697173173325959201) := rfl
  have hBridge3 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hInt4 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge8 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge10 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge9.trans hBridge8
  have hInt11 : (640204613318724776148641883019472498753141838497297899090387956886174396497273627371867830711697173173325959201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9280738998590960360887402150970455342043491977039986297078591486375173652347859510878204238548938536634773805541694033236356523451841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2060858016153828331148950322885096755920111493798093684698966964369959951992692961154613787102944596001 : Int) * (290274987062059639201 : Int) * (9280738998590960360887402150970455342043491977039986297078591486375173652347859510878204238548938536634773805541694033236356523451841 : Int) = (598215533975794413751488465985113070146574094953169905035577577709934132361417510297632828198955650270019495659514767435201 : Int) * 640204613318724776148641883019472498753141838497297899090387956886174396497273627371867830711697173173325959201 * 14496520027372186804641 := rfl
  have hBridge15 : (q11EdgeS000G023082F02LogP5 * (q11EdgeS000G023082F02LogY ^ 2)) = N3.frac (598215533975794413751488465985113070146574094953169905035577577709934132361417510297632828198955650270019495659514767435201) (9280738998590960360887402150970455342043491977039986297078591486375173652347859510878204238548938536634773805541694033236356523451841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9280738998590960360887402150970455342043491977039986297078591486375173652347859510878204238548938536634773805541694033236356523451841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9280738998590960360887402150970455342043491977039986297078591486375173652347859510878204238548938536634773805541694033236356523451841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (598215533975794413751488465985113070146574094953169905035577577709934132361417510297632828198955650270019495659514767435201 : Int) * 9280738998590960360887402150970455342043491977039986297078591486375173652347859510878204238548938536634773805541694033236356523451841 = (598215533975794413751488465985113070146574094953169905035577577709934132361417510297632828198955650270019495659514767435201 : Int) * 9280738998590960360887402150970455342043491977039986297078591486375173652347859510878204238548938536634773805541694033236356523451841 := rfl
  have hBridge19 : (q11EdgeS000G023082F02LogP5 * (q11EdgeS000G023082F02LogY ^ 2)) = q11EdgeS000G023082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F02LogY ^ 2) 5 q11EdgeS000G023082F02LogP5 q11EdgeS000G023082F02LogP6 q11EdgeS000G023082F02LogP5_exact hBridge19
def q11EdgeS000G023082F02LogPositive : QI := ⟨((3497341048297 : Rat) / 1099511627776), ((3497341048341 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082F02LogPositive_exact : logPos q11EdgeS000G023082F02LogArgument q11EdgeS000G023082F02LogK = q11EdgeS000G023082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082F02LogArgument q11EdgeS000G023082F02LogK q11EdgeS000G023082F02LogDown q11EdgeS000G023082F02LogUp q11EdgeS000G023082F02LogY q11EdgeS000G023082F02LogH0 q11EdgeS000G023082F02LogP6 q11EdgeS000G023082F02LogPositive
    q11EdgeS000G023082F02LogDown_exact q11EdgeS000G023082F02LogUp_exact q11EdgeS000G023082F02LogY_exact q11EdgeS000G023082F02LogH0_exact q11EdgeS000G023082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F02LogDown = N3.frac (51682018385) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G023082F02LogUp = N3.frac (826912294161) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082F02LogY = N3.frac (-17037458351) (120401495121) := rfl
  have hBridge7 : q11EdgeS000G023082F02LogH0 = N3.frac (82714657765808862322746543790697001673653659475663755841264833998768498607159706515898342452268842975283304823684) (82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795) := rfl
  have hBridge8 : q11EdgeS000G023082F02LogP6 = N3.frac (598215533975794413751488465985113070146574094953169905035577577709934132361417510297632828198955650270019495659514767435201) (9280738998590960360887402150970455342043491977039986297078591486375173652347859510878204238548938536634773805541694033236356523451841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (51682018385 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51682018384 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (120401495121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120401495120 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17037458351 : Int) * 1 < (0 : Int) * 120401495121 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17037458350 rfl
  have hBridge16 : q11EdgeS000G023082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G023082F02LogY) = N3.frac (17037458351) (120401495121) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17037458351) (120401495121))
  have hInt18 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17037458351 : Int) * (82714657765808862322746543790697001673653659475663755841264833998768498607159706515898342452268842975283304823684 : Int) * (9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195 : Int) = (-1409247536702187203650487359763197827275451517315357738225782576414947080310285010170001328880465617646348228359153548385084 : Int) * 120401495121 * 82159592042569679605742374987498970673319869273819897049933121133725714217150115512723038274667803890576831430795 := rfl
  have hBridge22 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogH0) = N3.frac (-1409247536702187203650487359763197827275451517315357738225782576414947080310285010170001328880465617646348228359153548385084) (9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1409247536702187203650487359763197827275451517315357738225782576414947080310285010170001328880465617646348228359153548385084 : Int) * (9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195 : Int) = (-2818495073404374407300974719526395654550903034630715476451565152829894160620570020340002657760931235292696456718307096770168 : Int) * 1 * 9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogH0)) = N3.frac (-2818495073404374407300974719526395654550903034630715476451565152829894160620570020340002657760931235292696456718307096770168) (9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9280738998590960360887402150970455342043491977039986297078591486375173652347859510878204238548938536634773805541694033236356523451841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1117414851258123939766088949310434184280197885443382554169614889400352608478688557093795554052891543338360598106866876904781991798203356239967761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17037458351 : Int) * (598215533975794413751488465985113070146574094953169905035577577709934132361417510297632828198955650270019495659514767435201 : Int) * (1117414851258123939766088949310434184280197885443382554169614889400352608478688557093795554052891543338360598106866876904781991798203356239967761 : Int) = (10192072245033822766429446403478244118647997608100151552470278153462468739060972111018032924330045233171579061257008127046688128813551 : Int) * 120401495121 * 9280738998590960360887402150970455342043491977039986297078591486375173652347859510878204238548938536634773805541694033236356523451841 := rfl
  have hBridge32 : ((-q11EdgeS000G023082F02LogY) * q11EdgeS000G023082F02LogP6) = N3.frac (10192072245033822766429446403478244118647997608100151552470278153462468739060972111018032924330045233171579061257008127046688128813551) (1117414851258123939766088949310434184280197885443382554169614889400352608478688557093795554052891543338360598106866876904781991798203356239967761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (120401495121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17037458351 : Int) * (-17037458351 : Int) * (14496520027372186804641 : Int) = (290274987062059639201 : Int) * 120401495121 * 120401495121 := rfl
  have hBridge37 : (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) = N3.frac (290274987062059639201) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G023082F02LogY ^ 2) = (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogY) := pow_two q11EdgeS000G023082F02LogY
  have hBridge39 : (q11EdgeS000G023082F02LogY ^ 2) = N3.frac (290274987062059639201) (14496520027372186804641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14496520027372186804641 - (290274987062059639201 : Int) * 1) * (14496520027372186804641 : Int) = (14206245040310127165440 : Int) * 1 * 14496520027372186804641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G023082F02LogY ^ 2)) = N3.frac (14206245040310127165440) (14496520027372186804641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1117414851258123939766088949310434184280197885443382554169614889400352608478688557093795554052891543338360598106866876904781991798203356239967761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14496520027372186804641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1095039992955617102153798639591884938562553646509531811136781567021259943647794899347699510358083148847803995648074435423686272807133111375626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14206245040310127165440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10192072245033822766429446403478244118647997608100151552470278153462468739060972111018032924330045233171579061257008127046688128813551 : Int) * 14496520027372186804641 * (1095039992955617102153798639591884938562553646509531811136781567021259943647794899347699510358083148847803995648074435423686272807133111375626240 : Int) = (10192072245033822766429446403478244118647997608100151552470278153462468739060972111018032924330045233171579061257008127046688128813551 : Int) * 1117414851258123939766088949310434184280197885443382554169614889400352608478688557093795554052891543338360598106866876904781991798203356239967761 * (14206245040310127165440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G023082F02LogY) * q11EdgeS000G023082F02LogP6) / ((1 : Rat) - (q11EdgeS000G023082F02LogY ^ 2))) = N3.frac (10192072245033822766429446403478244118647997608100151552470278153462468739060972111018032924330045233171579061257008127046688128813551) (1095039992955617102153798639591884938562553646509531811136781567021259943647794899347699510358083148847803995648074435423686272807133111375626240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1095039992955617102153798639591884938562553646509531811136781567021259943647794899347699510358083148847803995648074435423686272807133111375626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (547519996477808551076899319795942469281276823254765905568390783510629971823897449673849755179041574423901997824037217711843136403566555687813120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10192072245033822766429446403478244118647997608100151552470278153462468739060972111018032924330045233171579061257008127046688128813551 : Int) * (547519996477808551076899319795942469281276823254765905568390783510629971823897449673849755179041574423901997824037217711843136403566555687813120 : Int) = (10192072245033822766429446403478244118647997608100151552470278153462468739060972111018032924330045233171579061257008127046688128813551 : Int) * 1 * 1095039992955617102153798639591884938562553646509531811136781567021259943647794899347699510358083148847803995648074435423686272807133111375626240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G023082F02LogY) * q11EdgeS000G023082F02LogP6) / ((1 : Rat) - (q11EdgeS000G023082F02LogY ^ 2)))) = N3.frac (10192072245033822766429446403478244118647997608100151552470278153462468739060972111018032924330045233171579061257008127046688128813551) (547519996477808551076899319795942469281276823254765905568390783510629971823897449673849755179041574423901997824037217711843136403566555687813120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G023082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G023082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G023082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G023082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826912294161 : Int) * 68719476736 - (51682018385 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G023082F02LogUp - q11EdgeS000G023082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826912294160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (51682018385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (826912294160 : Int) = (1 : Int) * 1099511627776 * (51682018385 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G023082F02LogUp - q11EdgeS000G023082F02LogDown) / q11EdgeS000G023082F02LogDown) = N3.frac (1) (826912294160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (547519996477808551076899319795942469281276823254765905568390783510629971823897449673849755179041574423901997824037217711843136403566555687813120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (42159039728791258432921247624287570134658315390616974728766090330318507830440103624886431148786201230640453832450865763811921503074624787961610240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2818495073404374407300974719526395654550903034630715476451565152829894160620570020340002657760931235292696456718307096770168 : Int) * 547519996477808551076899319795942469281276823254765905568390783510629971823897449673849755179041574423901997824037217711843136403566555687813120 - (10192072245033822766429446403478244118647997608100151552470278153462468739060972111018032924330045233171579061257008127046688128813551 : Int) * 9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195) * (42159039728791258432921247624287570134658315390616974728766090330318507830440103624886431148786201230640453832450865763811921503074624787961610240 : Int) = (-12012069498091616080650778931696061597244966727190702304817792329689488073818475586094593049198829046108835285251043541180103444115641380216421603 : Int) * 9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195 * 547519996477808551076899319795942469281276823254765905568390783510629971823897449673849755179041574423901997824037217711843136403566555687813120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082F02LogY) * q11EdgeS000G023082F02LogP6) / ((1 : Rat) - (q11EdgeS000G023082F02LogY ^ 2))))) = N3.frac (-12012069498091616080650778931696061597244966727190702304817792329689488073818475586094593049198829046108835285251043541180103444115641380216421603) (42159039728791258432921247624287570134658315390616974728766090330318507830440103624886431148786201230640453832450865763811921503074624787961610240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G023082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (42159039728791258432921247624287570134658315390616974728766090330318507830440103624886431148786201230640453832450865763811921503074624787961610240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (804119867873978775652337028966666605656782443821277136397668654066438824280550072190979598022197746861275746010796847606886320172779556044800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12012069498091616080650778931696061597244966727190702304817792329689488073818475586094593049198829046108835285251043541180103444115641380216421603 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 42159039728791258432921247624287570134658315390616974728766090330318507830440103624886431148786201230640453832450865763811921503074624787961610240) * (804119867873978775652337028966666605656782443821277136397668654066438824280550072190979598022197746861275746010796847606886320172779556044800000000000000000000 : Int) = (2557755052901082889648632348360473152982427392421431808412830072324661511453757235770836845085918997554888660707883499793792939851914181968959833073755747085033 : Int) * 42159039728791258432921247624287570134658315390616974728766090330318507830440103624886431148786201230640453832450865763811921503074624787961610240 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082F02LogY) * q11EdgeS000G023082F02LogP6) / ((1 : Rat) - (q11EdgeS000G023082F02LogY ^ 2))))) + ((q11EdgeS000G023082F02LogK : Rat) * L2.lo)) = N3.frac (2557755052901082889648632348360473152982427392421431808412830072324661511453757235770836845085918997554888660707883499793792939851914181968959833073755747085033) (804119867873978775652337028966666605656782443821277136397668654066438824280550072190979598022197746861275746010796847606886320172779556044800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (547519996477808551076899319795942469281276823254765905568390783510629971823897449673849755179041574423901997824037217711843136403566555687813120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (42159039728791258432921247624287570134658315390616974728766090330318507830440103624886431148786201230640453832450865763811921503074624787961610240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2818495073404374407300974719526395654550903034630715476451565152829894160620570020340002657760931235292696456718307096770168 : Int) * 547519996477808551076899319795942469281276823254765905568390783510629971823897449673849755179041574423901997824037217711843136403566555687813120 + (10192072245033822766429446403478244118647997608100151552470278153462468739060972111018032924330045233171579061257008127046688128813551 : Int) * 9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195) * (42159039728791258432921247624287570134658315390616974728766090330318507830440103624886431148786201230640453832450865763811921503074624787961610240 : Int) = (-12012069496522036954915570225665926851109317132918910673170368990609065238185255400279203344102051975762008319342620365746524192550451408379134749 : Int) * 9892137720456803703353323765640309753516244325244184147690244977558578568868439967429709306251711848027071187390503641651195 * 547519996477808551076899319795942469281276823254765905568390783510629971823897449673849755179041574423901997824037217711843136403566555687813120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F02LogY) * q11EdgeS000G023082F02LogP6) / ((1 : Rat) - (q11EdgeS000G023082F02LogY ^ 2))))) = N3.frac (-12012069496522036954915570225665926851109317132918910673170368990609065238185255400279203344102051975762008319342620365746524192550451408379134749) (42159039728791258432921247624287570134658315390616974728766090330318507830440103624886431148786201230640453832450865763811921503074624787961610240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (42159039728791258432921247624287570134658315390616974728766090330318507830440103624886431148786201230640453832450865763811921503074624787961610240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826912294160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8431807945758251686584249524857514026931663078123394945753218066063701566088020724977286229757240246128090766490173152762384300614924957592322048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12012069496522036954915570225665926851109317132918910673170368990609065238185255400279203344102051975762008319342620365746524192550451408379134749 : Int) * 826912294160 + (1 : Int) * 42159039728791258432921247624287570134658315390616974728766090330318507830440103624886431148786201230640453832450865763811921503074624787961610240) * (8431807945758251686584249524857514026931663078123394945753218066063701566088020724977286229757240246128090766490173152762384300614924957592322048 : Int) = (-2402413899294210653063860454232402759556345498850023232942473152170965550969008916325231924807614417556608555693013994859903374336843693044390457 : Int) * 42159039728791258432921247624287570134658315390616974728766090330318507830440103624886431148786201230640453832450865763811921503074624787961610240 * 826912294160 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F02LogY) * q11EdgeS000G023082F02LogP6) / ((1 : Rat) - (q11EdgeS000G023082F02LogY ^ 2))))) + ((q11EdgeS000G023082F02LogUp - q11EdgeS000G023082F02LogDown) / q11EdgeS000G023082F02LogDown)) = N3.frac (-2402413899294210653063860454232402759556345498850023232942473152170965550969008916325231924807614417556608555693013994859903374336843693044390457) (8431807945758251686584249524857514026931663078123394945753218066063701566088020724977286229757240246128090766490173152762384300614924957592322048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G023082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8431807945758251686584249524857514026931663078123394945753218066063701566088020724977286229757240246128090766490173152762384300614924957592322048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (804119867873978775652337028966666605656782443821277136397668654066438824280550072190979598022197746861275746010796847606886320172779556044800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2402413899294210653063860454232402759556345498850023232942473152170965550969008916325231924807614417556608555693013994859903374336843693044390457 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 8431807945758251686584249524857514026931663078123394945753218066063701566088020724977286229757240246128090766490173152762384300614924957592322048) * (804119867873978775652337028966666605656782443821277136397668654066438824280550072190979598022197746861275746010796847606886320172779556044800000000000000000000 : Int) = (2557755052931992672354745626924506739324816412789283523324838703950556919943313766840020689925262211140746522465732326641513826875719366215281109271482437834007 : Int) * 8431807945758251686584249524857514026931663078123394945753218066063701566088020724977286229757240246128090766490173152762384300614924957592322048 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F02LogY) * q11EdgeS000G023082F02LogP6) / ((1 : Rat) - (q11EdgeS000G023082F02LogY ^ 2))))) + ((q11EdgeS000G023082F02LogUp - q11EdgeS000G023082F02LogDown) / q11EdgeS000G023082F02LogDown)) + ((q11EdgeS000G023082F02LogK : Rat) * L2.hi)) = N3.frac (2557755052931992672354745626924506739324816412789283523324838703950556919943313766840020689925262211140746522465732326641513826875719366215281109271482437834007) (804119867873978775652337028966666605656782443821277136397668654066438824280550072190979598022197746861275746010796847606886320172779556044800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (804119867873978775652337028966666605656782443821277136397668654066438824280550072190979598022197746861275746010796847606886320172779556044800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497341048297 : Int) * 804119867873978775652337028966666605656782443821277136397668654066438824280550072190979598022197746861275746010796847606886320172779556044800000000000000000000 ≤ (2557755052901082889648632348360473152982427392421431808412830072324661511453757235770836845085918997554888660707883499793792939851914181968959833073755747085033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 732575182396569133761079955861589103048723134193418944996177211777920149331418715842407694812236253188596404274276888496991904139399672780822943299600916676608 rfl
  have hInt115 : (2557755052901082889648632348360473152982427392421431808412830072324661511453757235770836845085918997554888660707883499793792939851914181968959833073755747085033 : Int) * 1099511627776 < ((3497341048297 : Int)+1) * 804119867873978775652337028966666605656782443821277136397668654066438824280550072190979598022197746861275746010796847606886320172779556044800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71544685477409641891257073105077502608059309627858191401491442288518674949131356348571903209961493672679341736519959109894416033379883263977056700399083323391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082F02LogY) * q11EdgeS000G023082F02LogP6) / ((1 : Rat) - (q11EdgeS000G023082F02LogY ^ 2))))) + ((q11EdgeS000G023082F02LogK : Rat) * L2.lo))) = N3.frac (3497341048297) 1099511627776 := root129_rdn_cert (3497341048297 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (804119867873978775652337028966666605656782443821277136397668654066438824280550072190979598022197746861275746010796847606886320172779556044800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497341048341 : Int)-1) * 804119867873978775652337028966666605656782443821277136397668654066438824280550072190979598022197746861275746010796847606886320172779556044800000000000000000000 < (2557755052931992672354745626924506739324816412789283523324838703950556919943313766840020689925262211140746522465732326641513826875719366215281109271482437834007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141086361216546920899284077950118913093735412974205248647039148797801677518012522738758956383148652892883677279575808659514328890176894878580719465764258578431 rfl
  have hInt119 : (2557755052931992672354745626924506739324816412789283523324838703950556919943313766840020689925262211140746522465732326641513826875719366215281109271482437834007 : Int) * 1099511627776 ≤ (3497341048341 : Int) * 804119867873978775652337028966666605656782443821277136397668654066438824280550072190979598022197746861275746010796847606886320172779556044800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 663033506657431854753052951016547692563047030847071887750629505268637146762537549452220641639049093968392068731221038947371991282602661166219280534235741421568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F02LogY) * q11EdgeS000G023082F02LogP6) / ((1 : Rat) - (q11EdgeS000G023082F02LogY ^ 2))))) + ((q11EdgeS000G023082F02LogUp - q11EdgeS000G023082F02LogDown) / q11EdgeS000G023082F02LogDown)) + ((q11EdgeS000G023082F02LogK : Rat) * L2.hi))) = N3.frac (3497341048341) 1099511627776 := root129_rup_cert (3497341048341 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G023082F02LogPositive.lo = N3.frac (3497341048297) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G023082F02LogPositive.hi = N3.frac (3497341048341) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497341048297 : Int) * 1099511627776 = (3497341048297 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082F02LogY) * q11EdgeS000G023082F02LogP6) / ((1 : Rat) - (q11EdgeS000G023082F02LogY ^ 2))))) + ((q11EdgeS000G023082F02LogK : Rat) * L2.lo))) = q11EdgeS000G023082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497341048341 : Int) * 1099511627776 = (3497341048341 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G023082F02LogY * q11EdgeS000G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082F02LogY) * q11EdgeS000G023082F02LogP6) / ((1 : Rat) - (q11EdgeS000G023082F02LogY ^ 2))))) + ((q11EdgeS000G023082F02LogUp - q11EdgeS000G023082F02LogDown) / q11EdgeS000G023082F02LogDown)) + ((q11EdgeS000G023082F02LogK : Rat) * L2.hi))) = q11EdgeS000G023082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G023082F02LogValue : QI := ⟨((3497341048297 : Rat) / 1099511627776), ((3497341048341 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082F02LogValue_exact : logI q11EdgeS000G023082F02LogArgument = q11EdgeS000G023082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082F02LogArgument q11EdgeS000G023082F02LogK q11EdgeS000G023082F02LogPositive q11EdgeS000G023082F02LogValue q11EdgeS000G023082F02LogK_exact q11EdgeS000G023082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F02LogArgument = N3.frac (37628059690743820367091905627292911032770361) (1563515617557413544393917181292284025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt7 : (0 : Int) * 1563515617557413544393917181292284025000000 < (37628059690743820367091905627292911032770361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37628059690743820367091905627292911032770360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082F02LogPositive.lo = N3.frac (3497341048297) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G023082F02LogPositive.hi = N3.frac (3497341048341) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G023082F02LogValue.lo = N3.frac (3497341048297) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G023082F02LogValue.hi = N3.frac (3497341048341) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497341048297 : Int) * 1099511627776 = (3497341048297 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G023082F02LogPositive.lo = q11EdgeS000G023082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497341048341 : Int) * 1099511627776 = (3497341048341 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G023082F02LogPositive.hi = q11EdgeS000G023082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082F02AtanMagnitude : Rat := ((6133954444183715584981 : Rat) / 51600071925000000000)
def q11EdgeS000G023082F02AtanReduced : Rat := ((51600071925000000000 : Rat) / 6133954444183715584981)
def q11EdgeS000G023082F02AtanRatio : Rat := ((51600071925000000000 : Rat) / 6133954444183715584981)
def q11EdgeS000G023082F02AtanDown : Rat := ((4624657681 : Rat) / 549755813888)
def q11EdgeS000G023082F02AtanUp : Rat := ((9249315363 : Rat) / 1099511627776)
def q11EdgeS000G023082F02AtanIndex : Nat := 0
theorem q11EdgeS000G023082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082F02AtanArgument = q11EdgeS000G023082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082F02AtanArgument = N3.frac (6133954444183715584981) (51600071925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (0 : Int) * 51600071925000000000 ≤ (6133954444183715584981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133954444183715584981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082F02AtanMagnitude = N3.frac (6133954444183715584981) (51600071925000000000) := rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133954444183715584981 : Int) * 51600071925000000000 = (6133954444183715584981 : Int) * 51600071925000000000 := rfl
  have hBridge11 : q11EdgeS000G023082F02AtanArgument = q11EdgeS000G023082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082F02AtanMagnitude = q11EdgeS000G023082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G023082F02AtanMagnitude = N3.frac (6133954444183715584981) (51600071925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (1 : Int) * 51600071925000000000 < (6133954444183715584981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6082354372258715584980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6133954444183715584981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133954444183715584981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 51600071925000000000 * (6133954444183715584981 : Int) = (51600071925000000000 : Int) * 1 * (6133954444183715584981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082F02AtanMagnitude) = N3.frac (51600071925000000000) (6133954444183715584981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082F02AtanReduced = N3.frac (51600071925000000000) (6133954444183715584981) := rfl
  have hInt14 : (6133954444183715584981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6133954444183715584981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (51600071925000000000 : Int) * 6133954444183715584981 = (51600071925000000000 : Int) * 6133954444183715584981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082F02AtanMagnitude) = q11EdgeS000G023082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082F02AtanIndex_exact : atIdx q11EdgeS000G023082F02AtanReduced = q11EdgeS000G023082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G023082F02AtanReduced = N3.frac (51600071925000000000) (6133954444183715584981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6133954444183715584981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6133954444183715584980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (51600071925000000000 : Int) * 8 < (1 : Int) * 6133954444183715584981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5721153868783715584980 rfl
  have hBridge13 : q11EdgeS000G023082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082F02AtanIndex]
theorem q11EdgeS000G023082F02AtanRatio_exact : (q11EdgeS000G023082F02AtanReduced - (q11EdgeS000G023082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082F02AtanReduced * ((q11EdgeS000G023082F02AtanIndex : Rat) / 4)) = q11EdgeS000G023082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G023082F02AtanReduced = N3.frac (51600071925000000000) (6133954444183715584981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6133954444183715584981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6133954444183715584981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((51600071925000000000 : Int) * 1 - (0 : Int) * 6133954444183715584981) * (6133954444183715584981 : Int) = (51600071925000000000 : Int) * 6133954444183715584981 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082F02AtanReduced - ((q11EdgeS000G023082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (51600071925000000000) (6133954444183715584981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6133954444183715584981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51600071925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6133954444183715584981 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082F02AtanReduced * ((q11EdgeS000G023082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082F02AtanReduced * ((q11EdgeS000G023082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6133954444183715584981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6133954444183715584981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (51600071925000000000 : Int) * 1 * (6133954444183715584981 : Int) = (51600071925000000000 : Int) * 6133954444183715584981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082F02AtanReduced - ((q11EdgeS000G023082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082F02AtanReduced * ((q11EdgeS000G023082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (51600071925000000000) (6133954444183715584981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082F02AtanRatio = N3.frac (51600071925000000000) (6133954444183715584981) := rfl
  have hInt35 : (6133954444183715584981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6133954444183715584981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (51600071925000000000 : Int) * 6133954444183715584981 = (51600071925000000000 : Int) * 6133954444183715584981 := rfl
  have hBridge38 : ((q11EdgeS000G023082F02AtanReduced - ((q11EdgeS000G023082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082F02AtanReduced * ((q11EdgeS000G023082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082F02AtanDown_exact : rdn q11EdgeS000G023082F02AtanRatio = q11EdgeS000G023082F02AtanDown := by
  have hBridge1 : q11EdgeS000G023082F02AtanRatio = N3.frac (51600071925000000000) (6133954444183715584981) := rfl
  have hInt2 : 0 < (6133954444183715584981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9249315362 : Int) * 6133954444183715584981 ≤ (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5218815678396420221878 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 < ((9249315362 : Int)+1) * 6133954444183715584981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 915138765787295363102 rfl
  have hBridge5 : (rdn q11EdgeS000G023082F02AtanRatio) = N3.frac (9249315362) 1099511627776 := root129_rdn_cert (9249315362 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9249315362 : Int) * 549755813888 = (4624657681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082F02AtanRatio) = q11EdgeS000G023082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082F02AtanUp_exact : rup q11EdgeS000G023082F02AtanRatio = q11EdgeS000G023082F02AtanUp := by
  have hBridge1 : q11EdgeS000G023082F02AtanRatio = N3.frac (51600071925000000000) (6133954444183715584981) := rfl
  have hInt2 : 0 < (6133954444183715584981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9249315363 : Int)-1) * 6133954444183715584981 < (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5218815678396420221877 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 ≤ (9249315363 : Int) * 6133954444183715584981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 915138765787295363103 rfl
  have hBridge5 : (rup q11EdgeS000G023082F02AtanRatio) = N3.frac (9249315363) 1099511627776 := root129_rup_cert (9249315363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082F02AtanUp = N3.frac (9249315363) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9249315363 : Int) * 1099511627776 = (9249315363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082F02AtanRatio) = q11EdgeS000G023082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082F02AtanH0 : Rat := ((1248226113215241329369692070974267822862897129179060799196737421152446456759134163998463750843156242680041212804855283891 : Rat) / (495 * 2 ^ 390))
def q11EdgeS000G023082F02AtanH1 : Rat := ((1376651943317749940433565117570344271749745234358581901812020494624225757685726428550052189784749 : Rat) / (495 * 2 ^ 312))
def q11EdgeS000G023082F02AtanH2 : Rat := ((2732953412593852325626037644127262122200324741937551952122807713510700531 : Rat) / (495 * 2 ^ 234))
def q11EdgeS000G023082F02AtanH3 : Rat := ((9042543684670927793124476311690625064015451051519 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G023082F02AtanH4 : Rat := ((3324353516812232339762135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G023082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082F02AtanP1 : Rat := ((21387458666432297761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G023082F02AtanP2 : Rat := ((457423388208350000545770575006165613121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G023082F02AtanP3 : Rat := ((9783123808365500539285249120803705143370782712333400522081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G023082F02AtanP4 : Rat := ((209236156080006870322306173707479390188744879426081345436589443935157847360641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G023082F02AtanP5 : Rat := ((4475029639684323849807978894870281739958887456476708356654834386811218028700650349360490863824801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G023082F02AtanP6 : Rat := ((95709511449807894919570310598109399701332943196364885249177922448232255489193458517756082768795974035467883368570561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G023082F02AtanH6_exact : hsum (-q11EdgeS000G023082F02AtanDown ^ 2) 6 0 = q11EdgeS000G023082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge8 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (-21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082F02AtanH5_exact : hsum (-q11EdgeS000G023082F02AtanDown ^ 2) 5 1 = q11EdgeS000G023082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge8 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (-21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21387458666432297761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH6)) = q11EdgeS000G023082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F02AtanDown ^ 2) 5 0 q11EdgeS000G023082F02AtanH6 q11EdgeS000G023082F02AtanH5 q11EdgeS000G023082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2ad3166f8a98b2da : q11EdgeS000G023082F02AtanH4 = N3.frac (3324353516812232339762135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanH4_exact : hsum (-q11EdgeS000G023082F02AtanDown ^ 2) 4 2 = q11EdgeS000G023082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge8 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (-21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F02AtanH4 = N3.frac (3324353516812232339762135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ad3166f8a98b2da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21387458666432297761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-21387458666432297761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH5) = N3.frac (-21387458666432297761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-21387458666432297761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324353516812232339762135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH5)) = N3.frac (3324353516812232339762135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324353516812232339762135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324353516812232339762135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH5)) = q11EdgeS000G023082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F02AtanDown ^ 2) 4 1 q11EdgeS000G023082F02AtanH5 q11EdgeS000G023082F02AtanH4 q11EdgeS000G023082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a92133603009d352 : q11EdgeS000G023082F02AtanH3 = N3.frac (9042543684670927793124476311690625064015451051519) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanH3_exact : hsum (-q11EdgeS000G023082F02AtanDown ^ 2) 3 3 = q11EdgeS000G023082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge8 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (-21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F02AtanH3 = N3.frac (9042543684670927793124476311690625064015451051519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a92133603009d352
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F02AtanH4 = N3.frac (3324353516812232339762135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ad3166f8a98b2da
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-21387458666432297761 : Int) * (3324353516812232339762135 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-71099473433430465831941534482302872233079735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH4) = N3.frac (-71099473433430465831941534482302872233079735) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-71099473433430465831941534482302872233079735 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042543684670927793124476311690625064015451051519 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH4)) = N3.frac (9042543684670927793124476311690625064015451051519) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042543684670927793124476311690625064015451051519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042543684670927793124476311690625064015451051519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH4)) = q11EdgeS000G023082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F02AtanDown ^ 2) 3 2 q11EdgeS000G023082F02AtanH4 q11EdgeS000G023082F02AtanH3 q11EdgeS000G023082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9eeded3181ebe188 : q11EdgeS000G023082F02AtanH2 = N3.frac (2732953412593852325626037644127262122200324741937551952122807713510700531) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanH2_exact : hsum (-q11EdgeS000G023082F02AtanDown ^ 2) 2 4 = q11EdgeS000G023082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge8 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (-21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F02AtanH2 = N3.frac (2732953412593852325626037644127262122200324741937551952122807713510700531) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9eeded3181ebe188
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F02AtanH3 = N3.frac (9042543684670927793124476311690625064015451051519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a92133603009d352
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-21387458666432297761 : Int) * (9042543684670927793124476311690625064015451051519 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-27628147042186839625135466887991394062882208384224744310375822764137 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH3) = N3.frac (-27628147042186839625135466887991394062882208384224744310375822764137) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-27628147042186839625135466887991394062882208384224744310375822764137 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732953412593852325626037644127262122200324741937551952122807713510700531 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH3)) = N3.frac (2732953412593852325626037644127262122200324741937551952122807713510700531) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732953412593852325626037644127262122200324741937551952122807713510700531 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732953412593852325626037644127262122200324741937551952122807713510700531 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH3)) = q11EdgeS000G023082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F02AtanDown ^ 2) 2 3 q11EdgeS000G023082F02AtanH3 q11EdgeS000G023082F02AtanH2 q11EdgeS000G023082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9fbe2e46c15a58a6 : q11EdgeS000G023082F02AtanH1 = N3.frac (1376651943317749940433565117570344271749745234358581901812020494624225757685726428550052189784749) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanH1_exact : hsum (-q11EdgeS000G023082F02AtanDown ^ 2) 1 5 = q11EdgeS000G023082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge8 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (-21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F02AtanH1 = N3.frac (1376651943317749940433565117570344271749745234358581901812020494624225757685726428550052189784749) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9fbe2e46c15a58a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F02AtanH2 = N3.frac (2732953412593852325626037644127262122200324741937551952122807713510700531) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9eeded3181ebe188
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-21387458666432297761 : Int) * (2732953412593852325626037644127262122200324741937551952122807713510700531 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-58450928149136110101216484249864615279164816604453817908666667439299946327050956935092811091 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH2) = N3.frac (-58450928149136110101216484249864615279164816604453817908666667439299946327050956935092811091) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-58450928149136110101216484249864615279164816604453817908666667439299946327050956935092811091 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1376651943317749940433565117570344271749745234358581901812020494624225757685726428550052189784749 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH2)) = N3.frac (1376651943317749940433565117570344271749745234358581901812020494624225757685726428550052189784749) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1376651943317749940433565117570344271749745234358581901812020494624225757685726428550052189784749 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1376651943317749940433565117570344271749745234358581901812020494624225757685726428550052189784749 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH2)) = q11EdgeS000G023082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F02AtanDown ^ 2) 1 4 q11EdgeS000G023082F02AtanH2 q11EdgeS000G023082F02AtanH1 q11EdgeS000G023082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_810155732987956c : q11EdgeS000G023082F02AtanH0 = N3.frac (1248226113215241329369692070974267822862897129179060799196737421152446456759134163998463750843156242680041212804855283891) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanH0_exact : hsum (-q11EdgeS000G023082F02AtanDown ^ 2) 0 6 = q11EdgeS000G023082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge8 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (-21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F02AtanH0 = N3.frac (1248226113215241329369692070974267822862897129179060799196737421152446456759134163998463750843156242680041212804855283891) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_810155732987956c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F02AtanH1 = N3.frac (1376651943317749940433565117570344271749745234358581901812020494624225757685726428550052189784749) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9fbe2e46c15a58a6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-21387458666432297761 : Int) * (1376651943317749940433565117570344271749745234358581901812020494624225757685726428550052189784749 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-29443086535772075307919398281862482029010909284551243864513894058008961897468171140204111597884820712761928064646989 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH1) = N3.frac (-29443086535772075307919398281862482029010909284551243864513894058008961897468171140204111597884820712761928064646989) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-29443086535772075307919398281862482029010909284551243864513894058008961897468171140204111597884820712761928064646989 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1248226113215241329369692070974267822862897129179060799196737421152446456759134163998463750843156242680041212804855283891 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH1)) = N3.frac (1248226113215241329369692070974267822862897129179060799196737421152446456759134163998463750843156242680041212804855283891) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1248226113215241329369692070974267822862897129179060799196737421152446456759134163998463750843156242680041212804855283891 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1248226113215241329369692070974267822862897129179060799196737421152446456759134163998463750843156242680041212804855283891 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082F02AtanDown ^ 2)) * q11EdgeS000G023082F02AtanH1)) = q11EdgeS000G023082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F02AtanDown ^ 2) 0 5 q11EdgeS000G023082F02AtanH1 q11EdgeS000G023082F02AtanH0 q11EdgeS000G023082F02AtanH1_exact hBridge33
theorem q11EdgeS000G023082F02AtanP0_exact : (q11EdgeS000G023082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G023082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ef4045f298a6f1a4 : q11EdgeS000G023082F02AtanP1 = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanP1_exact : (q11EdgeS000G023082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G023082F02AtanP1 = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ef4045f298a6f1a4
  have hBridge2 : q11EdgeS000G023082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge10 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21387458666432297761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F02AtanP0 * (q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21387458666432297761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (21387458666432297761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F02AtanP0 * (q11EdgeS000G023082F02AtanDown ^ 2)) = q11EdgeS000G023082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F02AtanDown ^ 2) 0 q11EdgeS000G023082F02AtanP0 q11EdgeS000G023082F02AtanP1 q11EdgeS000G023082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d6569a9ffda9e8a8 : q11EdgeS000G023082F02AtanP2 = N3.frac (457423388208350000545770575006165613121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanP2_exact : (q11EdgeS000G023082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G023082F02AtanP2 = N3.frac (457423388208350000545770575006165613121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d6569a9ffda9e8a8
  have hBridge2 : q11EdgeS000G023082F02AtanP1 = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ef4045f298a6f1a4
  have hBridge3 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge10 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21387458666432297761 : Int) * (21387458666432297761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (457423388208350000545770575006165613121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F02AtanP1 * (q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (457423388208350000545770575006165613121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (457423388208350000545770575006165613121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (457423388208350000545770575006165613121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F02AtanP1 * (q11EdgeS000G023082F02AtanDown ^ 2)) = q11EdgeS000G023082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F02AtanDown ^ 2) 1 q11EdgeS000G023082F02AtanP1 q11EdgeS000G023082F02AtanP2 q11EdgeS000G023082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_41edebc18c63a996 : q11EdgeS000G023082F02AtanP3 = N3.frac (9783123808365500539285249120803705143370782712333400522081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanP3_exact : (q11EdgeS000G023082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G023082F02AtanP3 = N3.frac (9783123808365500539285249120803705143370782712333400522081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41edebc18c63a996
  have hBridge2 : q11EdgeS000G023082F02AtanP2 = N3.frac (457423388208350000545770575006165613121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d6569a9ffda9e8a8
  have hBridge3 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge10 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (457423388208350000545770575006165613121 : Int) * (21387458666432297761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9783123808365500539285249120803705143370782712333400522081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F02AtanP2 * (q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (9783123808365500539285249120803705143370782712333400522081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9783123808365500539285249120803705143370782712333400522081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9783123808365500539285249120803705143370782712333400522081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F02AtanP2 * (q11EdgeS000G023082F02AtanDown ^ 2)) = q11EdgeS000G023082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F02AtanDown ^ 2) 2 q11EdgeS000G023082F02AtanP2 q11EdgeS000G023082F02AtanP3 q11EdgeS000G023082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff7b65c04c61b6fe : q11EdgeS000G023082F02AtanP4 = N3.frac (209236156080006870322306173707479390188744879426081345436589443935157847360641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanP4_exact : (q11EdgeS000G023082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G023082F02AtanP4 = N3.frac (209236156080006870322306173707479390188744879426081345436589443935157847360641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ff7b65c04c61b6fe
  have hBridge2 : q11EdgeS000G023082F02AtanP3 = N3.frac (9783123808365500539285249120803705143370782712333400522081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_41edebc18c63a996
  have hBridge3 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge10 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9783123808365500539285249120803705143370782712333400522081 : Int) * (21387458666432297761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (209236156080006870322306173707479390188744879426081345436589443935157847360641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F02AtanP3 * (q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (209236156080006870322306173707479390188744879426081345436589443935157847360641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209236156080006870322306173707479390188744879426081345436589443935157847360641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (209236156080006870322306173707479390188744879426081345436589443935157847360641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F02AtanP3 * (q11EdgeS000G023082F02AtanDown ^ 2)) = q11EdgeS000G023082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F02AtanDown ^ 2) 3 q11EdgeS000G023082F02AtanP3 q11EdgeS000G023082F02AtanP4 q11EdgeS000G023082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_768242b9bbe60e0c : q11EdgeS000G023082F02AtanP5 = N3.frac (4475029639684323849807978894870281739958887456476708356654834386811218028700650349360490863824801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanP5_exact : (q11EdgeS000G023082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G023082F02AtanP5 = N3.frac (4475029639684323849807978894870281739958887456476708356654834386811218028700650349360490863824801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_768242b9bbe60e0c
  have hBridge2 : q11EdgeS000G023082F02AtanP4 = N3.frac (209236156080006870322306173707479390188744879426081345436589443935157847360641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ff7b65c04c61b6fe
  have hBridge3 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge10 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (209236156080006870322306173707479390188744879426081345436589443935157847360641 : Int) * (21387458666432297761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4475029639684323849807978894870281739958887456476708356654834386811218028700650349360490863824801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F02AtanP4 * (q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (4475029639684323849807978894870281739958887456476708356654834386811218028700650349360490863824801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4475029639684323849807978894870281739958887456476708356654834386811218028700650349360490863824801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4475029639684323849807978894870281739958887456476708356654834386811218028700650349360490863824801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F02AtanP4 * (q11EdgeS000G023082F02AtanDown ^ 2)) = q11EdgeS000G023082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F02AtanDown ^ 2) 4 q11EdgeS000G023082F02AtanP4 q11EdgeS000G023082F02AtanP5 q11EdgeS000G023082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ba725b7551a528a : q11EdgeS000G023082F02AtanP6 = N3.frac (95709511449807894919570310598109399701332943196364885249177922448232255489193458517756082768795974035467883368570561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanP6_exact : (q11EdgeS000G023082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G023082F02AtanP6 = N3.frac (95709511449807894919570310598109399701332943196364885249177922448232255489193458517756082768795974035467883368570561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6ba725b7551a528a
  have hBridge2 : q11EdgeS000G023082F02AtanP5 = N3.frac (4475029639684323849807978894870281739958887456476708356654834386811218028700650349360490863824801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_768242b9bbe60e0c
  have hBridge3 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4624657681 : Int) * (4624657681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21387458666432297761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F02AtanDown ^ 2) = (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanDown) := pow_two q11EdgeS000G023082F02AtanDown
  have hBridge10 : (q11EdgeS000G023082F02AtanDown ^ 2) = N3.frac (21387458666432297761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4475029639684323849807978894870281739958887456476708356654834386811218028700650349360490863824801 : Int) * (21387458666432297761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (95709511449807894919570310598109399701332943196364885249177922448232255489193458517756082768795974035467883368570561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F02AtanP5 * (q11EdgeS000G023082F02AtanDown ^ 2)) = N3.frac (95709511449807894919570310598109399701332943196364885249177922448232255489193458517756082768795974035467883368570561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95709511449807894919570310598109399701332943196364885249177922448232255489193458517756082768795974035467883368570561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (95709511449807894919570310598109399701332943196364885249177922448232255489193458517756082768795974035467883368570561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F02AtanP5 * (q11EdgeS000G023082F02AtanDown ^ 2)) = q11EdgeS000G023082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F02AtanDown ^ 2) 5 q11EdgeS000G023082F02AtanP5 q11EdgeS000G023082F02AtanP6 q11EdgeS000G023082F02AtanP5_exact hBridge19
def q11EdgeS000G023082F02AtanSeries : QI := ⟨((22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217 : Rat) / (6435 * 2 ^ 507)), ((22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G023082F02AtanShifted : QI := ⟨((22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217 : Rat) / (6435 * 2 ^ 507)), ((22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS000G023082F02AtanPositive : QI := ⟨((80347858772575575787377265469041719248052258968159370251452387097451198185431191685265798209298333999803205458254391712564139004301072406580343469561593061432595109277853 : Rat) / (122737884521484375 * 2 ^ 507)), ((80347858772622347859542819965398949717707473145865440687940295736756730664638821685848291389092227799958423683619788809931492354319906879977517092864408244552384770838371 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS000G023082F02AtanValue : QI := ⟨((858929864491 : Rat) / 549755813888), ((214732466123 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_0a537fdc54893f5f : q11EdgeS000G023082F02AtanSeries.lo = N3.frac (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aba943980318dd77 : q11EdgeS000G023082F02AtanSeries.hi = N3.frac (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanSeries_exact : atser q11EdgeS000G023082F02AtanRatio = q11EdgeS000G023082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082F02AtanRatio q11EdgeS000G023082F02AtanDown q11EdgeS000G023082F02AtanUp q11EdgeS000G023082F02AtanH0 q11EdgeS000G023082F02AtanP6 q11EdgeS000G023082F02AtanSeries
    q11EdgeS000G023082F02AtanDown_exact q11EdgeS000G023082F02AtanUp_exact q11EdgeS000G023082F02AtanH0_exact q11EdgeS000G023082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F02AtanDown = N3.frac (4624657681) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G023082F02AtanUp = N3.frac (9249315363) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082F02AtanH0 = N3.frac (1248226113215241329369692070974267822862897129179060799196737421152446456759134163998463750843156242680041212804855283891) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_810155732987956c
  have hBridge7 : q11EdgeS000G023082F02AtanP6 = N3.frac (95709511449807894919570310598109399701332943196364885249177922448232255489193458517756082768795974035467883368570561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6ba725b7551a528a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4624657681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4624657681 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (4624657681 : Int) * (1248226113215241329369692070974267822862897129179060799196737421152446456759134163998463750843156242680041212804855283891 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (5772618482105641420138197324635944840354044618370792749371190344872793378192364178445009057536872743993352620194529542739948716771 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanH0) = N3.frac (5772618482105641420138197324635944840354044618370792749371190344872793378192364178445009057536872743993352620194529542739948716771) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4624657681 : Int) * (95709511449807894919570310598109399701332943196364885249177922448232255489193458517756082768795974035467883368570561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (442623727271111527214231714127102339407068501691405557846294277985839625220052940429095543061184048445003113249271998919129041 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanP6) = N3.frac (442623727271111527214231714127102339407068501691405557846294277985839625220052940429095543061184048445003113249271998919129041) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (442623727271111527214231714127102339407068501691405557846294277985839625220052940429095543061184048445003113249271998919129041 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (442623727271111527214231714127102339407068501691405557846294277985839625220052940429095543061184048445003113249271998919129041 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanP6) / (13 : Rat)) = N3.frac (442623727271111527214231714127102339407068501691405557846294277985839625220052940429095543061184048445003113249271998919129041) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((5772618482105641420138197324635944840354044618370792749371190344872793378192364178445009057536872743993352620194529542739948716771 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (442623727271111527214231714127102339407068501691405557846294277985839625220052940429095543061184048445003113249271998919129041 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanH0) - ((q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanP6) / (13 : Rat))) = N3.frac (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((5772618482105641420138197324635944840354044618370792749371190344872793378192364178445009057536872743993352620194529542739948716771 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (442623727271111527214231714127102339407068501691405557846294277985839625220052940429095543061184048445003113249271998919129041 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (22680669471856887178711082011235652126074593152820735179630640083714573655629080083626354917777906333787229417453259302545249875504646272985937997016427807 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanH0) + ((q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanP6) / (13 : Rat))) = N3.frac (22680669471856887178711082011235652126074593152820735179630640083714573655629080083626354917777906333787229417453259302545249875504646272985937997016427807) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9249315363 : Int) * 549755813888 - (4624657681 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G023082F02AtanUp - q11EdgeS000G023082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((22680669471856887178711082011235652126074593152820735179630640083714573655629080083626354917777906333787229417453259302545249875504646272985937997016427807 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanH0) + ((q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G023082F02AtanUp - q11EdgeS000G023082F02AtanDown)) = N3.frac (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082F02AtanSeries.lo = N3.frac (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a537fdc54893f5f
  have hBridge52 : q11EdgeS000G023082F02AtanSeries.hi = N3.frac (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aba943980318dd77
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanH0) - ((q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanP6) / (13 : Rat))) = q11EdgeS000G023082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanH0) + ((q11EdgeS000G023082F02AtanDown * q11EdgeS000G023082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G023082F02AtanUp - q11EdgeS000G023082F02AtanDown)) = q11EdgeS000G023082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3e8625eac8dfa976 : q11EdgeS000G023082F02AtanShifted.lo = N3.frac (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9675631ec58010a : q11EdgeS000G023082F02AtanShifted.hi = N3.frac (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanShifted_exact : atanS q11EdgeS000G023082F02AtanReduced = q11EdgeS000G023082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082F02AtanReduced q11EdgeS000G023082F02AtanRatio q11EdgeS000G023082F02AtanIndex q11EdgeS000G023082F02AtanSeries q11EdgeS000G023082F02AtanShifted
    q11EdgeS000G023082F02AtanIndex_exact q11EdgeS000G023082F02AtanRatio_exact q11EdgeS000G023082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F02AtanSeries.lo = N3.frac (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a537fdc54893f5f
  have hBridge5 : q11EdgeS000G023082F02AtanSeries.hi = N3.frac (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aba943980318dd77
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082F02AtanSeries.lo) = N3.frac (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082F02AtanSeries.hi) = N3.frac (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082F02AtanShifted.lo = N3.frac (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e8625eac8dfa976
  have hBridge17 : q11EdgeS000G023082F02AtanShifted.hi = N3.frac (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9675631ec58010a
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082F02AtanSeries.lo) = q11EdgeS000G023082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082F02AtanSeries.hi) = q11EdgeS000G023082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9da73ddc4a1048fa : q11EdgeS000G023082F02AtanPositive.lo = N3.frac (80347858772575575787377265469041719248052258968159370251452387097451198185431191685265798209298333999803205458254391712564139004301072406580343469561593061432595109277853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4c1ad5a0b9b033a : q11EdgeS000G023082F02AtanPositive.hi = N3.frac (80347858772622347859542819965398949717707473145865440687940295736756730664638821685848291389092227799958423683619788809931492354319906879977517092864408244552384770838371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F02AtanPositive_exact : atanP q11EdgeS000G023082F02AtanMagnitude = q11EdgeS000G023082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082F02AtanMagnitude q11EdgeS000G023082F02AtanReduced q11EdgeS000G023082F02AtanShifted q11EdgeS000G023082F02AtanPositive
    q11EdgeS000G023082F02AtanReduced_exact q11EdgeS000G023082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F02AtanMagnitude = N3.frac (6133954444183715584981) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (1 : Int) * 51600071925000000000 < (6133954444183715584981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6082354372258715584980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082F02AtanShifted.lo = N3.frac (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e8625eac8dfa976
  have hBridge24 : q11EdgeS000G023082F02AtanShifted.hi = N3.frac (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9675631ec58010a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (22680669474309090782383373272092656297671153843432579545847569936714900198010582419967320709461764948681464138450999329616325512508089598608035179138739487 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (80347858772575575787377265469041719248052258968159370251452387097451198185431191685265798209298333999803205458254391712564139004301072406580343469561593061432595109277853 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082F02AtanShifted.hi) = N3.frac (80347858772575575787377265469041719248052258968159370251452387097451198185431191685265798209298333999803205458254391712564139004301072406580343469561593061432595109277853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (22680669471856887178711081573038162127674181210731338193799324070716756981137577815795019711796677365934818392648671671973041914951564156206659067078677217 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (80347858772622347859542819965398949717707473145865440687940295736756730664638821685848291389092227799958423683619788809931492354319906879977517092864408244552384770838371 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082F02AtanShifted.lo) = N3.frac (80347858772622347859542819965398949717707473145865440687940295736756730664638821685848291389092227799958423683619788809931492354319906879977517092864408244552384770838371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082F02AtanPositive.lo = N3.frac (80347858772575575787377265469041719248052258968159370251452387097451198185431191685265798209298333999803205458254391712564139004301072406580343469561593061432595109277853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9da73ddc4a1048fa
  have hBridge46 : q11EdgeS000G023082F02AtanPositive.hi = N3.frac (80347858772622347859542819965398949717707473145865440687940295736756730664638821685848291389092227799958423683619788809931492354319906879977517092864408244552384770838371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4c1ad5a0b9b033a
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (80347858772575575787377265469041719248052258968159370251452387097451198185431191685265798209298333999803205458254391712564139004301072406580343469561593061432595109277853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (80347858772575575787377265469041719248052258968159370251452387097451198185431191685265798209298333999803205458254391712564139004301072406580343469561593061432595109277853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082F02AtanShifted.hi) = q11EdgeS000G023082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (80347858772622347859542819965398949717707473145865440687940295736756730664638821685848291389092227799958423683619788809931492354319906879977517092864408244552384770838371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (80347858772622347859542819965398949717707473145865440687940295736756730664638821685848291389092227799958423683619788809931492354319906879977517092864408244552384770838371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082F02AtanShifted.lo) = q11EdgeS000G023082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082F02AtanValue_exact : atanI q11EdgeS000G023082F02AtanArgument = q11EdgeS000G023082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082F02AtanArgument q11EdgeS000G023082F02AtanMagnitude q11EdgeS000G023082F02AtanPositive q11EdgeS000G023082F02AtanValue
    q11EdgeS000G023082F02AtanMagnitude_exact q11EdgeS000G023082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F02AtanArgument = N3.frac (6133954444183715584981) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (0 : Int) * 51600071925000000000 ≤ (6133954444183715584981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133954444183715584981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082F02AtanPositive.lo = N3.frac (80347858772575575787377265469041719248052258968159370251452387097451198185431191685265798209298333999803205458254391712564139004301072406580343469561593061432595109277853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9da73ddc4a1048fa
  have hBridge10 : q11EdgeS000G023082F02AtanPositive.hi = N3.frac (80347858772622347859542819965398949717707473145865440687940295736756730664638821685848291389092227799958423683619788809931492354319906879977517092864408244552384770838371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4c1ad5a0b9b033a
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1717859728982 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (80347858772575575787377265469041719248052258968159370251452387097451198185431191685265798209298333999803205458254391712564139004301072406580343469561593061432595109277853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51261578096723614456523152834000276029551508593854046574700429419868233291206262510206891094918683236321516547726514842027649327835874943413582073424615106028751896444928 rfl
  have hInt13 : (80347858772575575787377265469041719248052258968159370251452387097451198185431191685265798209298333999803205458254391712564139004301072406580343469561593061432595109277853 : Int) * 1099511627776 < ((1717859728982 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164858821761915166364727290720428424828597769151622176092978670216290585415028409406983524508058099777008384795089300902802444314448553408119769928984893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS000G023082F02AtanPositive.lo) = N3.frac (1717859728982) 1099511627776 := root129_rdn_cert (1717859728982 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1717859728984 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (80347858772622347859542819965398949717707473145865440687940295736756730664638821685848291389092227799958423683619788809931492354319906879977517092864408244552384770838371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 51261578379443450481009608787069085590686237530179630368706291745801846034173875874195420869430374332232766526209156819272569658915690561962047585398463887170034410192895 rfl
  have hInt17 : (80347858772622347859542819965398949717707473145865440687940295736756730664638821685848291389092227799958423683619788809931492354319906879977517092864408244552384770838371 : Int) * 1099511627776 ≤ (1717859728984 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164858539042079141878271337651618863693868832826038382087116344282677842447415045418453749996367003865758406312447323657882113234632934859654257955136112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS000G023082F02AtanPositive.hi) = N3.frac (1717859728984) 1099511627776 := root129_rup_cert (1717859728984 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082F02AtanValue.lo = N3.frac (858929864491) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G023082F02AtanValue.hi = N3.frac (214732466123) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717859728982 : Int) * 549755813888 = (858929864491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082F02AtanPositive.lo) = q11EdgeS000G023082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717859728984 : Int) * 137438953472 = (214732466123 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082F02AtanPositive.hi) = q11EdgeS000G023082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082F02 : EV := ⟨⟨((1627692203027 : Rat) / 549755813888), ((3255384406163 : Rat) / 1099511627776)⟩, ⟨((3497341048297 : Rat) / 2199023255552), ((3497341048341 : Rat) / 2199023255552)⟩, ⟨((858929864491 : Rat) / 549755813888), ((214732466123 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G023082F02AtU_exact : edge q11EdgeS000G023082F02U q11EdgeS000G023082Y = q11EdgeS000G023082F02 := by
  refine q11Edge082_exact q11EdgeS000G023082F02U q11EdgeS000G023082Y q11EdgeS000G023082F02LogArgument q11EdgeS000G023082F02AtanArgument q11EdgeS000G023082F02LogValue q11EdgeS000G023082F02AtanValue q11EdgeS000G023082F02
    q11EdgeS000G023082F02LogArgument_exact q11EdgeS000G023082F02AtanArgument_exact q11EdgeS000G023082F02LogValue_exact q11EdgeS000G023082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F02U = N3.frac (6133954444183715584981) (1250406181029753845000) := rfl
  have hBridge5 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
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
  have hInt17 : 0 < (1250406181029753845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250406181029753844999 rfl
  have hInt18 : (0 : Int) * 1250406181029753845000 ≤ (6133954444183715584981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133954444183715584981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082F02LogValue.lo = N3.frac (3497341048297) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G023082F02LogValue.hi = N3.frac (3497341048341) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497341048297 : Int) * (2199023255552 : Int) = (3497341048297 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.lo) = N3.frac (3497341048297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497341048341 : Int) * (2199023255552 : Int) = (3497341048341 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.hi) = N3.frac (3497341048341) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082F02AtanValue.lo = N3.frac (858929864491) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G023082F02AtanValue.hi = N3.frac (214732466123) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497341048297 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298317792745 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298317792745) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549934454194078552801817919488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6133954444183715584981 : Int) * (1298317792745 : Int) * (549934454194078552801817919488000 : Int) = (1592764438954196984313077678552569 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.lo) - (1 : Rat))) = N3.frac (1592764438954196984313077678552569) (549934454194078552801817919488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (858929864491 : Int) * (2148181461695619346882101248 : Int) = (138502633707081573484921875 : Int) * 250081236205950769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082F02AtanValue.lo) = N3.frac (138502633707081573484921875) (2148181461695619346882101248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549934454194078552801817919488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549934454194078552801817919488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1592764438954196984313077678552569 : Int) * 2148181461695619346882101248 + (138502633707081573484921875 : Int) * 549934454194078552801817919488000) * (549934454194078552801817919488000 : Int) = (1628221113183209867125217678552569 : Int) * 549934454194078552801817919488000 * 2148181461695619346882101248 := rfl
  have hBridge57 : ((q11EdgeS000G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F02AtanValue.lo)) = N3.frac (1628221113183209867125217678552569) (549934454194078552801817919488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497341048341 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298317792789 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298317792789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6133954444183715584981 : Int) * (1298317792789 : Int) * (2749672270970392764009089597440000 : Int) = (7963822195040878917109471878502009 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.hi) - (1 : Rat))) = N3.frac (7963822195040878917109471878502009) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537045365423904836720525312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (214732466123 : Int) * (537045365423904836720525312 : Int) = (34625658426810705927421875 : Int) * 250081236205950769 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082F02AtanValue.hi) = N3.frac (34625658426810705927421875) (537045365423904836720525312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537045365423904836720525312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7963822195040878917109471878502009 : Int) * 537045365423904836720525312 + (34625658426810705927421875 : Int) * 2749672270970392764009089597440000) * (2749672270970392764009089597440000 : Int) = (8141105566186149731457871878502009 : Int) * 2749672270970392764009089597440000 * 537045365423904836720525312 := rfl
  have hBridge77 : ((q11EdgeS000G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F02AtanValue.hi)) = N3.frac (8141105566186149731457871878502009) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549934454194078552801817919488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3255384406054 : Int) * 549934454194078552801817919488000 ≤ (1628221113183209867125217678552569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100735058906853959770192996204544 rfl
  have hInt80 : (1628221113183209867125217678552569 : Int) * 1099511627776 < ((3255384406054 : Int)+1) * 549934454194078552801817919488000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449199395287224593031624923283455 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F02AtanValue.lo))) = N3.frac (3255384406054) 1099511627776 := root129_rdn_cert (3255384406054 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749672270970392764009089597440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3255384406163 : Int)-1) * 2749672270970392764009089597440000 < (8141105566186149731457871878502009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517595913678037168132780650921983 rfl
  have hInt84 : (8141105566186149731457871878502009 : Int) * 1099511627776 ≤ (3255384406163 : Int) * 2749672270970392764009089597440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2232076357292355595876308946518016 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F02AtanValue.hi))) = N3.frac (3255384406163) 1099511627776 := root129_rup_cert (3255384406163 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082F02.g.lo = N3.frac (1627692203027) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3255384406054 : Int) * 549755813888 = (1627692203027 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F02AtanValue.lo))) = q11EdgeS000G023082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082F02.g.hi = N3.frac (3255384406163) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3255384406163 : Int) * 1099511627776 = (3255384406163 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F02AtanValue.hi))) = q11EdgeS000G023082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082F02.l.lo = N3.frac (3497341048297) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497341048297 : Int) * 2199023255552 = (3497341048297 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.lo) = q11EdgeS000G023082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082F02.l.hi = N3.frac (3497341048341) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497341048341 : Int) * 2199023255552 = (3497341048341 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F02LogValue.hi) = q11EdgeS000G023082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082F02.a.lo = N3.frac (858929864491) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858929864491 : Int) * 549755813888 = (858929864491 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G023082F02AtanValue.lo = q11EdgeS000G023082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082F02.a.hi = N3.frac (214732466123) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (214732466123 : Int) * 137438953472 = (214732466123 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G023082F02AtanValue.hi = q11EdgeS000G023082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082F02_exact : edge (q11EdgeS000G023082X + frequencyEdge 2) q11EdgeS000G023082Y = q11EdgeS000G023082F02 := by
  rw [q11EdgeS000G023082F02U_exact]
  exact q11EdgeS000G023082F02AtU_exact

end Li2Lean.P0.Q11Data
end
