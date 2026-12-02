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
def q11EdgeS000G023082F00U : Rat := ((3633142082124207894981 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082F00LogArgument : Rat := ((13202383956324489757565267982059611124990361 : Rat) / 1563515617557413544393917181292284025000000)
def q11EdgeS000G023082F00AtanArgument : Rat := ((1211047360708069298327 : Rat) / 17200023975000000000)
theorem q11EdgeS000G023082F00U_exact : q11EdgeS000G023082X + frequencyEdge 0 = q11EdgeS000G023082F00U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 2 + (1 : Int) * 1250406181029753845000) * (1250406181029753845000 : Int) = (3633142082124207894981 : Int) * 1250406181029753845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G023082X + frequencyEdge 0) = N3.frac (3633142082124207894981) (1250406181029753845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082F00U = N3.frac (3633142082124207894981) (1250406181029753845000) := rfl
  have hInt9 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633142082124207894981 : Int) * 1250406181029753845000 = (3633142082124207894981 : Int) * 1250406181029753845000 := rfl
  have hBridge12 : (q11EdgeS000G023082X + frequencyEdge 0) = q11EdgeS000G023082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082F00LogArgument_exact : q11EdgeS000G023082F00U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082F00LogArgument := by
  have hBridge1 : q11EdgeS000G023082F00U = N3.frac (3633142082124207894981) (1250406181029753845000) := rfl
  have hInt2 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633142082124207894981 : Int) * (3633142082124207894981 : Int) * (1563515617557413544393917181292284025000000 : Int) = (13199721388901824584359642982059611124990361 : Int) * 1250406181029753845000 * 1250406181029753845000 := rfl
  have hBridge6 : (q11EdgeS000G023082F00U * q11EdgeS000G023082F00U) = N3.frac (13199721388901824584359642982059611124990361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00U ^ 2) = (q11EdgeS000G023082F00U * q11EdgeS000G023082F00U) := pow_two q11EdgeS000G023082F00U
  have hBridge8 : (q11EdgeS000G023082F00U ^ 2) = N3.frac (13199721388901824584359642982059611124990361) (1563515617557413544393917181292284025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13199721388901824584359642982059611124990361 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 1563515617557413544393917181292284025000000) * (1563515617557413544393917181292284025000000 : Int) = (13202383956324489757565267982059611124990361 : Int) * 1563515617557413544393917181292284025000000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082F00U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (13202383956324489757565267982059611124990361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082F00LogArgument = N3.frac (13202383956324489757565267982059611124990361) (1563515617557413544393917181292284025000000) := rfl
  have hInt23 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13202383956324489757565267982059611124990361 : Int) * 1563515617557413544393917181292284025000000 = (13202383956324489757565267982059611124990361 : Int) * 1563515617557413544393917181292284025000000 := rfl
  have hBridge26 : ((q11EdgeS000G023082F00U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082F00AtanArgument_exact : q11EdgeS000G023082F00U / q11EdgeS000G023082Y = q11EdgeS000G023082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G023082F00U = N3.frac (3633142082124207894981) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633142082124207894981 : Int) * 250081236205950769 * (17200023975000000000 : Int) = (1211047360708069298327 : Int) * 1250406181029753845000 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082F00U / q11EdgeS000G023082Y) = N3.frac (1211047360708069298327) (17200023975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082F00AtanArgument = N3.frac (1211047360708069298327) (17200023975000000000) := rfl
  have hInt10 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1211047360708069298327 : Int) * 17200023975000000000 = (1211047360708069298327 : Int) * 17200023975000000000 := rfl
  have hBridge13 : (q11EdgeS000G023082F00U / q11EdgeS000G023082Y) = q11EdgeS000G023082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082F00LogK : Int := 3
def q11EdgeS000G023082F00LogDown : Rat := ((290134907179 : Rat) / 274877906944)
def q11EdgeS000G023082F00LogUp : Rat := ((1160539628717 : Rat) / 1099511627776)
def q11EdgeS000G023082F00LogY : Rat := ((15257000235 : Rat) / 565012814123)
theorem q11EdgeS000G023082F00LogK_exact : logRed q11EdgeS000G023082F00LogArgument = q11EdgeS000G023082F00LogK := by
  have hBridge1 : q11EdgeS000G023082F00LogArgument = N3.frac (13202383956324489757565267982059611124990361) (1563515617557413544393917181292284025000000) := rfl
  have hInt2 : (1563515617557413544393917181292284025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-772865660246248928033512114351762451156759 : Int) * 13202383956324489757565267982059611124990361 + (6526106345627547881517437552201563954017967 : Int) * 1563515617557413544393917181292284025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082F00LogArgument.num = (13202383956324489757565267982059611124990361 : Int) ∧ q11EdgeS000G023082F00LogArgument.den = (1563515617557413544393917181292284025000000 : Nat) := N3.canonical hInt2 (-772865660246248928033512114351762451156759) (6526106345627547881517437552201563954017967) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13202383956324489757565267982059611124990361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13202383956324489757565267982059611124990361 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13202383956324489757565267982059611124990361 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563515617557413544393917181292284025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563515617557413544393917181292284025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563515617557413544393917181292284025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12508124940459308355151337450338272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13202383956324489757565267982059611124990361 : Int) * 1 * (12508124940459308355151337450338272200000000 : Int) = (13202383956324489757565267982059611124990361 : Int) * 1563515617557413544393917181292284025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082F00LogArgument / pow2z (3 : Int)) = N3.frac (13202383956324489757565267982059611124990361) (12508124940459308355151337450338272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12508124940459308355151337450338272200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12508124940459308355151337450338272199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13202383956324489757565267982059611124990361 : Int) * 3 ≤ (4 : Int) * 12508124940459308355151337450338272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10425347892863764147909545855174255425028917 rfl
  have hBridge42 : (q11EdgeS000G023082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12508124940459308355151337450338272200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12508124940459308355151337450338272199999999 rfl
  have hInt45 : (2 : Int) * 12508124940459308355151337450338272200000000 ≤ (13202383956324489757565267982059611124990361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14590901988054852562393129045502288974971083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G023082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G023082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13202383956324489757565267982059611124990361 : Int) - (Nat.log2 1563515617557413544393917181292284025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G023082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G023082F00LogDown_exact : rdn (q11EdgeS000G023082F00LogArgument / pow2z q11EdgeS000G023082F00LogK) = q11EdgeS000G023082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G023082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G023082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F00LogArgument = N3.frac (13202383956324489757565267982059611124990361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12508124940459308355151337450338272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13202383956324489757565267982059611124990361 : Int) * 1 * (12508124940459308355151337450338272200000000 : Int) = (13202383956324489757565267982059611124990361 : Int) * 1563515617557413544393917181292284025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F00LogArgument / pow2z q11EdgeS000G023082F00LogK) = N3.frac (13202383956324489757565267982059611124990361) (12508124940459308355151337450338272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12508124940459308355151337450338272200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160539628716 : Int) * 12508124940459308355151337450338272200000000 ≤ (13202383956324489757565267982059611124990361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8101298399737578909613285510765920219867136 rfl
  have hInt18 : (13202383956324489757565267982059611124990361 : Int) * 1099511627776 < ((1160539628716 : Int)+1) * 12508124940459308355151337450338272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4406826540721729445538051939572351980132863 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082F00LogArgument / pow2z q11EdgeS000G023082F00LogK)) = N3.frac (1160539628716) 1099511627776 := root129_rdn_cert (1160539628716 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082F00LogDown = N3.frac (290134907179) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160539628716 : Int) * 274877906944 = (290134907179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082F00LogArgument / pow2z q11EdgeS000G023082F00LogK)) = q11EdgeS000G023082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082F00LogUp_exact : rup (q11EdgeS000G023082F00LogArgument / pow2z q11EdgeS000G023082F00LogK) = q11EdgeS000G023082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G023082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G023082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F00LogArgument = N3.frac (13202383956324489757565267982059611124990361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12508124940459308355151337450338272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13202383956324489757565267982059611124990361 : Int) * 1 * (12508124940459308355151337450338272200000000 : Int) = (13202383956324489757565267982059611124990361 : Int) * 1563515617557413544393917181292284025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F00LogArgument / pow2z q11EdgeS000G023082F00LogK) = N3.frac (13202383956324489757565267982059611124990361) (12508124940459308355151337450338272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12508124940459308355151337450338272200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160539628717 : Int)-1) * 12508124940459308355151337450338272200000000 < (13202383956324489757565267982059611124990361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8101298399737578909613285510765920219867135 rfl
  have hInt18 : (13202383956324489757565267982059611124990361 : Int) * 1099511627776 ≤ (1160539628717 : Int) * 12508124940459308355151337450338272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4406826540721729445538051939572351980132864 rfl
  have hBridge19 : (rup (q11EdgeS000G023082F00LogArgument / pow2z q11EdgeS000G023082F00LogK)) = N3.frac (1160539628717) 1099511627776 := root129_rup_cert (1160539628717 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082F00LogUp = N3.frac (1160539628717) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160539628717 : Int) * 1099511627776 = (1160539628717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082F00LogArgument / pow2z q11EdgeS000G023082F00LogK)) = q11EdgeS000G023082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082F00LogY_exact : logCoordinate q11EdgeS000G023082F00LogDown = q11EdgeS000G023082F00LogY := by
  have hBridge1 : q11EdgeS000G023082F00LogDown = N3.frac (290134907179) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((290134907179 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (15257000235 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082F00LogDown - (1 : Rat)) = N3.frac (15257000235) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((290134907179 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (565012814123 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082F00LogDown + (1 : Rat)) = N3.frac (565012814123) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15257000235 : Int) * 274877906944 * (565012814123 : Int) = (15257000235 : Int) * 274877906944 * (565012814123 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082F00LogDown - (1 : Rat)) / (q11EdgeS000G023082F00LogDown + (1 : Rat))) = N3.frac (15257000235) (565012814123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082F00LogDown = ((q11EdgeS000G023082F00LogDown - (1 : Rat)) / (q11EdgeS000G023082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082F00LogDown = N3.frac (15257000235) (565012814123) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt23 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15257000235 : Int) * 565012814123 = (15257000235 : Int) * 565012814123 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082F00LogDown = q11EdgeS000G023082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082F00LogH0 : Rat := ((255375534996192666739416571587134023161781218093657284824112495225485776284277172713364120516478797466381969184165970748 : Rat) / 255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973)
def q11EdgeS000G023082F00LogH1 : Rat := ((800105330466905917967367918845927217857890838164181561453916707919155976688387353018747212999117 : Rat) / 2399265777934674437712071940540330866854228488872924226955947866252425432921131157059981227909511)
def q11EdgeS000G023082F00LogH2 : Rat := ((2506494590455367780817607325176764143142507640264297088414060138211928928 : Rat) / 12525945396899837130036797075295189721086001814056611896978239938033420265)
def q11EdgeS000G023082F00LogH3 : Rat := ((1121688456172217853346067278764848578260306687751 : Rat) / 7847366116538081927966995997403507201164151575357)
def q11EdgeS000G023082F00LogH4 : Rat := ((3513729265860646341347444 : Rat) / 31604708532195983077653771)
def q11EdgeS000G023082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082F00LogP1 : Rat := ((232776056170790055225 : Rat) / 319239480123191748259129)
def q11EdgeS000G023082F00LogP2 : Rat := ((54184692326426806947764628163758549800625 : Rat) / 101913845669325739324246701264980613002131838641)
def q11EdgeS000G023082F00LogP3 : Rat := ((12612898984573303288754116245795371893258986899014656489515625 : Rat) / 32534923108830745792303369026740752522301303413134056875268155683203689)
def q11EdgeS000G023082F00LogP4 : Rat := ((2935980882509536096570633225208762887431541196607417201534517217803778227250390625 : Rat) / 10386431939111144752000311430910523233135188263519152497644795957802707501823078601991260726881)
def q11EdgeS000G023082F00LogP5 : Rat := ((683426050823405532012695034109084983222110605446158535895205432319151628010438290792621814746572265625 : Rat) / 3315759132576756221586865591271808053633333560412905550759923113475921050181346772930573070954524686603614378883946649)
def q11EdgeS000G023082F00LogP6 : Rat := ((159085220795050265192829979505716966439842961690251373081627951954674329832756858535139032497196220274278671625547119140625 : Rat) / 1058521221697528880614459437560148110675127987541005014817992988319287487738516236043771995037444151773843214390660574542058187214870663208721)
theorem q11EdgeS000G023082F00LogH6_exact : hsum (q11EdgeS000G023082F00LogY ^ 2) 6 0 = q11EdgeS000G023082F00LogH6 := by
  have hBridge1 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt2 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge6 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge8 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082F00LogH5_exact : hsum (q11EdgeS000G023082F00LogY ^ 2) 5 1 = q11EdgeS000G023082F00LogH5 := by
  have hBridge1 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt2 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge6 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge8 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (232776056170790055225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 319239480123191748259129 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH6)) = q11EdgeS000G023082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F00LogY ^ 2) 5 0 q11EdgeS000G023082F00LogH6 q11EdgeS000G023082F00LogH5 q11EdgeS000G023082F00LogH6_exact hBridge32
theorem q11EdgeS000G023082F00LogH4_exact : hsum (q11EdgeS000G023082F00LogY ^ 2) 4 2 = q11EdgeS000G023082F00LogH4 := by
  have hBridge1 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt2 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge6 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge8 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F00LogH4 = N3.frac (3513729265860646341347444) (31604708532195983077653771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3511634281355109230850419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (232776056170790055225 : Int) * (1 : Int) * (3511634281355109230850419 : Int) = (232776056170790055225 : Int) * 319239480123191748259129 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH5) = N3.frac (232776056170790055225) (3511634281355109230850419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3511634281355109230850419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31604708532195983077653771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3511634281355109230850419 + (232776056170790055225 : Int) * 9) * (31604708532195983077653771 : Int) = (3513729265860646341347444 : Int) * 9 * 3511634281355109230850419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH5)) = N3.frac (3513729265860646341347444) (31604708532195983077653771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31604708532195983077653771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31604708532195983077653771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3513729265860646341347444 : Int) * 31604708532195983077653771 = (3513729265860646341347444 : Int) * 31604708532195983077653771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH5)) = q11EdgeS000G023082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F00LogY ^ 2) 4 1 q11EdgeS000G023082F00LogH5 q11EdgeS000G023082F00LogH4 q11EdgeS000G023082F00LogH5_exact hBridge32
theorem q11EdgeS000G023082F00LogH3_exact : hsum (q11EdgeS000G023082F00LogY ^ 2) 3 3 = q11EdgeS000G023082F00LogH3 := by
  have hBridge1 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt2 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge6 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge8 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F00LogH3 = N3.frac (1121688456172217853346067278764848578260306687751) (7847366116538081927966995997403507201164151575357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F00LogH4 = N3.frac (3513729265860646341347444) (31604708532195983077653771) := rfl
  have hInt19 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31604708532195983077653771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1121052302362583132566713713914786743023450225051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (232776056170790055225 : Int) * (3513729265860646341347444 : Int) * (1121052302362583132566713713914786743023450225051 : Int) = (90879115662102968479080692865976462408066100 : Int) * 319239480123191748259129 * 31604708532195983077653771 := rfl
  have hBridge23 : ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH4) = N3.frac (90879115662102968479080692865976462408066100) (1121052302362583132566713713914786743023450225051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1121052302362583132566713713914786743023450225051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7847366116538081927966995997403507201164151575357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1121052302362583132566713713914786743023450225051 + (90879115662102968479080692865976462408066100 : Int) * 7) * (7847366116538081927966995997403507201164151575357 : Int) = (1121688456172217853346067278764848578260306687751 : Int) * 7 * 1121052302362583132566713713914786743023450225051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH4)) = N3.frac (1121688456172217853346067278764848578260306687751) (7847366116538081927966995997403507201164151575357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7847366116538081927966995997403507201164151575357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7847366116538081927966995997403507201164151575357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1121688456172217853346067278764848578260306687751 : Int) * 7847366116538081927966995997403507201164151575357 = (1121688456172217853346067278764848578260306687751 : Int) * 7847366116538081927966995997403507201164151575357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH4)) = q11EdgeS000G023082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F00LogY ^ 2) 3 2 q11EdgeS000G023082F00LogH4 q11EdgeS000G023082F00LogH3 q11EdgeS000G023082F00LogH4_exact hBridge32
theorem q11EdgeS000G023082F00LogH2_exact : hsum (q11EdgeS000G023082F00LogY ^ 2) 2 4 = q11EdgeS000G023082F00LogH2 := by
  have hBridge1 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt2 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge6 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge8 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F00LogH2 = N3.frac (2506494590455367780817607325176764143142507640264297088414060138211928928) (12525945396899837130036797075295189721086001814056611896978239938033420265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F00LogH3 = N3.frac (1121688456172217853346067278764848578260306687751) (7847366116538081927966995997403507201164151575357) := rfl
  have hInt19 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7847366116538081927966995997403507201164151575357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2505189079379967426007359415059037944217200362811322379395647987606684053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (232776056170790055225 : Int) * (1121688456172217853346067278764848578260306687751 : Int) * (2505189079379967426007359415059037944217200362811322379395647987606684053 : Int) = (261102215080070962049582023545239785061455490594941803682430121048975 : Int) * 319239480123191748259129 * 7847366116538081927966995997403507201164151575357 := rfl
  have hBridge23 : ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH3) = N3.frac (261102215080070962049582023545239785061455490594941803682430121048975) (2505189079379967426007359415059037944217200362811322379395647987606684053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2505189079379967426007359415059037944217200362811322379395647987606684053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12525945396899837130036797075295189721086001814056611896978239938033420265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2505189079379967426007359415059037944217200362811322379395647987606684053 + (261102215080070962049582023545239785061455490594941803682430121048975 : Int) * 5) * (12525945396899837130036797075295189721086001814056611896978239938033420265 : Int) = (2506494590455367780817607325176764143142507640264297088414060138211928928 : Int) * 5 * 2505189079379967426007359415059037944217200362811322379395647987606684053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH3)) = N3.frac (2506494590455367780817607325176764143142507640264297088414060138211928928) (12525945396899837130036797075295189721086001814056611896978239938033420265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12525945396899837130036797075295189721086001814056611896978239938033420265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12525945396899837130036797075295189721086001814056611896978239938033420265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2506494590455367780817607325176764143142507640264297088414060138211928928 : Int) * 12525945396899837130036797075295189721086001814056611896978239938033420265 = (2506494590455367780817607325176764143142507640264297088414060138211928928 : Int) * 12525945396899837130036797075295189721086001814056611896978239938033420265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH3)) = q11EdgeS000G023082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F00LogY ^ 2) 2 3 q11EdgeS000G023082F00LogH3 q11EdgeS000G023082F00LogH2 q11EdgeS000G023082F00LogH3_exact hBridge32
theorem q11EdgeS000G023082F00LogH1_exact : hsum (q11EdgeS000G023082F00LogY ^ 2) 1 5 = q11EdgeS000G023082F00LogH1 := by
  have hBridge1 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt2 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge6 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge8 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F00LogH1 = N3.frac (800105330466905917967367918845927217857890838164181561453916707919155976688387353018747212999117) (2399265777934674437712071940540330866854228488872924226955947866252425432921131157059981227909511) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F00LogH2 = N3.frac (2506494590455367780817607325176764143142507640264297088414060138211928928) (12525945396899837130036797075295189721086001814056611896978239938033420265) := rfl
  have hInt19 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12525945396899837130036797075295189721086001814056611896978239938033420265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (799755259311558145904023980180110288951409496290974742318649288750808477640377052353327075969837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (232776056170790055225 : Int) * (2506494590455367780817607325176764143142507640264297088414060138211928928 : Int) * (799755259311558145904023980180110288951409496290974742318649288750808477640377052353327075969837 : Int) = (116690385115924021114646221938976302160447291068939711755806389449166349336766888473379009760 : Int) * 319239480123191748259129 * 12525945396899837130036797075295189721086001814056611896978239938033420265 := rfl
  have hBridge23 : ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH2) = N3.frac (116690385115924021114646221938976302160447291068939711755806389449166349336766888473379009760) (799755259311558145904023980180110288951409496290974742318649288750808477640377052353327075969837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (799755259311558145904023980180110288951409496290974742318649288750808477640377052353327075969837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2399265777934674437712071940540330866854228488872924226955947866252425432921131157059981227909511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 799755259311558145904023980180110288951409496290974742318649288750808477640377052353327075969837 + (116690385115924021114646221938976302160447291068939711755806389449166349336766888473379009760 : Int) * 3) * (2399265777934674437712071940540330866854228488872924226955947866252425432921131157059981227909511 : Int) = (800105330466905917967367918845927217857890838164181561453916707919155976688387353018747212999117 : Int) * 3 * 799755259311558145904023980180110288951409496290974742318649288750808477640377052353327075969837 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH2)) = N3.frac (800105330466905917967367918845927217857890838164181561453916707919155976688387353018747212999117) (2399265777934674437712071940540330866854228488872924226955947866252425432921131157059981227909511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2399265777934674437712071940540330866854228488872924226955947866252425432921131157059981227909511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2399265777934674437712071940540330866854228488872924226955947866252425432921131157059981227909511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (800105330466905917967367918845927217857890838164181561453916707919155976688387353018747212999117 : Int) * 2399265777934674437712071940540330866854228488872924226955947866252425432921131157059981227909511 = (800105330466905917967367918845927217857890838164181561453916707919155976688387353018747212999117 : Int) * 2399265777934674437712071940540330866854228488872924226955947866252425432921131157059981227909511 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH2)) = q11EdgeS000G023082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F00LogY ^ 2) 1 4 q11EdgeS000G023082F00LogH2 q11EdgeS000G023082F00LogH1 q11EdgeS000G023082F00LogH2_exact hBridge32
theorem q11EdgeS000G023082F00LogH0_exact : hsum (q11EdgeS000G023082F00LogY ^ 2) 0 6 = q11EdgeS000G023082F00LogH0 := by
  have hBridge1 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt2 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge6 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge8 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082F00LogH0 = N3.frac (255375534996192666739416571587134023161781218093657284824112495225485776284277172713364120516478797466381969184165970748) (255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082F00LogH1 = N3.frac (800105330466905917967367918845927217857890838164181561453916707919155976688387353018747212999117) (2399265777934674437712071940540330866854228488872924226955947866252425432921131157059981227909511) := rfl
  have hInt19 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2399265777934674437712071940540330866854228488872924226955947866252425432921131157059981227909511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (232776056170790055225 : Int) * (800105330466905917967367918845927217857890838164181561453916707919155976688387353018747212999117 : Int) * (255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 : Int) = (62081787782437677227921059204803032014533941863557415598415487839855420313471197709994052980396597903662010102078775 : Int) * 319239480123191748259129 * 2399265777934674437712071940540330866854228488872924226955947866252425432921131157059981227909511 := rfl
  have hBridge23 : ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH1) = N3.frac (62081787782437677227921059204803032014533941863557415598415487839855420313471197709994052980396597903662010102078775) (255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 + (62081787782437677227921059204803032014533941863557415598415487839855420313471197709994052980396597903662010102078775 : Int) * 1) * (255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 : Int) = (255375534996192666739416571587134023161781218093657284824112495225485776284277172713364120516478797466381969184165970748 : Int) * 1 * 255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH1)) = N3.frac (255375534996192666739416571587134023161781218093657284824112495225485776284277172713364120516478797466381969184165970748) (255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255375534996192666739416571587134023161781218093657284824112495225485776284277172713364120516478797466381969184165970748 : Int) * 255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 = (255375534996192666739416571587134023161781218093657284824112495225485776284277172713364120516478797466381969184165970748 : Int) * 255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082F00LogY ^ 2) * q11EdgeS000G023082F00LogH1)) = q11EdgeS000G023082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082F00LogY ^ 2) 0 5 q11EdgeS000G023082F00LogH1 q11EdgeS000G023082F00LogH0 q11EdgeS000G023082F00LogH1_exact hBridge32
theorem q11EdgeS000G023082F00LogP0_exact : (q11EdgeS000G023082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082F00LogP0 := by
  have hBridge1 : q11EdgeS000G023082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082F00LogP1_exact : (q11EdgeS000G023082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082F00LogP1 := by
  have hBridge1 : q11EdgeS000G023082F00LogP1 = N3.frac (232776056170790055225) (319239480123191748259129) := rfl
  have hBridge2 : q11EdgeS000G023082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt4 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge8 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge10 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (232776056170790055225 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 1 * 319239480123191748259129 := rfl
  have hBridge15 : (q11EdgeS000G023082F00LogP0 * (q11EdgeS000G023082F00LogY ^ 2)) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232776056170790055225 : Int) * 319239480123191748259129 = (232776056170790055225 : Int) * 319239480123191748259129 := rfl
  have hBridge19 : (q11EdgeS000G023082F00LogP0 * (q11EdgeS000G023082F00LogY ^ 2)) = q11EdgeS000G023082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F00LogY ^ 2) 0 q11EdgeS000G023082F00LogP0 q11EdgeS000G023082F00LogP1 q11EdgeS000G023082F00LogP0_exact hBridge19
theorem q11EdgeS000G023082F00LogP2_exact : (q11EdgeS000G023082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082F00LogP2 := by
  have hBridge1 : q11EdgeS000G023082F00LogP2 = N3.frac (54184692326426806947764628163758549800625) (101913845669325739324246701264980613002131838641) := rfl
  have hBridge2 : q11EdgeS000G023082F00LogP1 = N3.frac (232776056170790055225) (319239480123191748259129) := rfl
  have hBridge3 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt4 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge8 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge10 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge9.trans hBridge8
  have hInt11 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101913845669325739324246701264980613002131838641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232776056170790055225 : Int) * (232776056170790055225 : Int) * (101913845669325739324246701264980613002131838641 : Int) = (54184692326426806947764628163758549800625 : Int) * 319239480123191748259129 * 319239480123191748259129 := rfl
  have hBridge15 : (q11EdgeS000G023082F00LogP1 * (q11EdgeS000G023082F00LogY ^ 2)) = N3.frac (54184692326426806947764628163758549800625) (101913845669325739324246701264980613002131838641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101913845669325739324246701264980613002131838641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101913845669325739324246701264980613002131838641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54184692326426806947764628163758549800625 : Int) * 101913845669325739324246701264980613002131838641 = (54184692326426806947764628163758549800625 : Int) * 101913845669325739324246701264980613002131838641 := rfl
  have hBridge19 : (q11EdgeS000G023082F00LogP1 * (q11EdgeS000G023082F00LogY ^ 2)) = q11EdgeS000G023082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F00LogY ^ 2) 1 q11EdgeS000G023082F00LogP1 q11EdgeS000G023082F00LogP2 q11EdgeS000G023082F00LogP1_exact hBridge19
theorem q11EdgeS000G023082F00LogP3_exact : (q11EdgeS000G023082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082F00LogP3 := by
  have hBridge1 : q11EdgeS000G023082F00LogP3 = N3.frac (12612898984573303288754116245795371893258986899014656489515625) (32534923108830745792303369026740752522301303413134056875268155683203689) := rfl
  have hBridge2 : q11EdgeS000G023082F00LogP2 = N3.frac (54184692326426806947764628163758549800625) (101913845669325739324246701264980613002131838641) := rfl
  have hBridge3 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt4 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge8 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge10 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge9.trans hBridge8
  have hInt11 : (101913845669325739324246701264980613002131838641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32534923108830745792303369026740752522301303413134056875268155683203689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54184692326426806947764628163758549800625 : Int) * (232776056170790055225 : Int) * (32534923108830745792303369026740752522301303413134056875268155683203689 : Int) = (12612898984573303288754116245795371893258986899014656489515625 : Int) * 101913845669325739324246701264980613002131838641 * 319239480123191748259129 := rfl
  have hBridge15 : (q11EdgeS000G023082F00LogP2 * (q11EdgeS000G023082F00LogY ^ 2)) = N3.frac (12612898984573303288754116245795371893258986899014656489515625) (32534923108830745792303369026740752522301303413134056875268155683203689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32534923108830745792303369026740752522301303413134056875268155683203689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32534923108830745792303369026740752522301303413134056875268155683203689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12612898984573303288754116245795371893258986899014656489515625 : Int) * 32534923108830745792303369026740752522301303413134056875268155683203689 = (12612898984573303288754116245795371893258986899014656489515625 : Int) * 32534923108830745792303369026740752522301303413134056875268155683203689 := rfl
  have hBridge19 : (q11EdgeS000G023082F00LogP2 * (q11EdgeS000G023082F00LogY ^ 2)) = q11EdgeS000G023082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F00LogY ^ 2) 2 q11EdgeS000G023082F00LogP2 q11EdgeS000G023082F00LogP3 q11EdgeS000G023082F00LogP2_exact hBridge19
theorem q11EdgeS000G023082F00LogP4_exact : (q11EdgeS000G023082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082F00LogP4 := by
  have hBridge1 : q11EdgeS000G023082F00LogP4 = N3.frac (2935980882509536096570633225208762887431541196607417201534517217803778227250390625) (10386431939111144752000311430910523233135188263519152497644795957802707501823078601991260726881) := rfl
  have hBridge2 : q11EdgeS000G023082F00LogP3 = N3.frac (12612898984573303288754116245795371893258986899014656489515625) (32534923108830745792303369026740752522301303413134056875268155683203689) := rfl
  have hBridge3 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt4 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge8 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge10 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge9.trans hBridge8
  have hInt11 : (32534923108830745792303369026740752522301303413134056875268155683203689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10386431939111144752000311430910523233135188263519152497644795957802707501823078601991260726881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12612898984573303288754116245795371893258986899014656489515625 : Int) * (232776056170790055225 : Int) * (10386431939111144752000311430910523233135188263519152497644795957802707501823078601991260726881 : Int) = (2935980882509536096570633225208762887431541196607417201534517217803778227250390625 : Int) * 32534923108830745792303369026740752522301303413134056875268155683203689 * 319239480123191748259129 := rfl
  have hBridge15 : (q11EdgeS000G023082F00LogP3 * (q11EdgeS000G023082F00LogY ^ 2)) = N3.frac (2935980882509536096570633225208762887431541196607417201534517217803778227250390625) (10386431939111144752000311430910523233135188263519152497644795957802707501823078601991260726881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10386431939111144752000311430910523233135188263519152497644795957802707501823078601991260726881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10386431939111144752000311430910523233135188263519152497644795957802707501823078601991260726881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2935980882509536096570633225208762887431541196607417201534517217803778227250390625 : Int) * 10386431939111144752000311430910523233135188263519152497644795957802707501823078601991260726881 = (2935980882509536096570633225208762887431541196607417201534517217803778227250390625 : Int) * 10386431939111144752000311430910523233135188263519152497644795957802707501823078601991260726881 := rfl
  have hBridge19 : (q11EdgeS000G023082F00LogP3 * (q11EdgeS000G023082F00LogY ^ 2)) = q11EdgeS000G023082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F00LogY ^ 2) 3 q11EdgeS000G023082F00LogP3 q11EdgeS000G023082F00LogP4 q11EdgeS000G023082F00LogP3_exact hBridge19
theorem q11EdgeS000G023082F00LogP5_exact : (q11EdgeS000G023082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082F00LogP5 := by
  have hBridge1 : q11EdgeS000G023082F00LogP5 = N3.frac (683426050823405532012695034109084983222110605446158535895205432319151628010438290792621814746572265625) (3315759132576756221586865591271808053633333560412905550759923113475921050181346772930573070954524686603614378883946649) := rfl
  have hBridge2 : q11EdgeS000G023082F00LogP4 = N3.frac (2935980882509536096570633225208762887431541196607417201534517217803778227250390625) (10386431939111144752000311430910523233135188263519152497644795957802707501823078601991260726881) := rfl
  have hBridge3 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt4 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge8 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge10 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge9.trans hBridge8
  have hInt11 : (10386431939111144752000311430910523233135188263519152497644795957802707501823078601991260726881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3315759132576756221586865591271808053633333560412905550759923113475921050181346772930573070954524686603614378883946649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2935980882509536096570633225208762887431541196607417201534517217803778227250390625 : Int) * (232776056170790055225 : Int) * (3315759132576756221586865591271808053633333560412905550759923113475921050181346772930573070954524686603614378883946649 : Int) = (683426050823405532012695034109084983222110605446158535895205432319151628010438290792621814746572265625 : Int) * 10386431939111144752000311430910523233135188263519152497644795957802707501823078601991260726881 * 319239480123191748259129 := rfl
  have hBridge15 : (q11EdgeS000G023082F00LogP4 * (q11EdgeS000G023082F00LogY ^ 2)) = N3.frac (683426050823405532012695034109084983222110605446158535895205432319151628010438290792621814746572265625) (3315759132576756221586865591271808053633333560412905550759923113475921050181346772930573070954524686603614378883946649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3315759132576756221586865591271808053633333560412905550759923113475921050181346772930573070954524686603614378883946649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3315759132576756221586865591271808053633333560412905550759923113475921050181346772930573070954524686603614378883946649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (683426050823405532012695034109084983222110605446158535895205432319151628010438290792621814746572265625 : Int) * 3315759132576756221586865591271808053633333560412905550759923113475921050181346772930573070954524686603614378883946649 = (683426050823405532012695034109084983222110605446158535895205432319151628010438290792621814746572265625 : Int) * 3315759132576756221586865591271808053633333560412905550759923113475921050181346772930573070954524686603614378883946649 := rfl
  have hBridge19 : (q11EdgeS000G023082F00LogP4 * (q11EdgeS000G023082F00LogY ^ 2)) = q11EdgeS000G023082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F00LogY ^ 2) 4 q11EdgeS000G023082F00LogP4 q11EdgeS000G023082F00LogP5 q11EdgeS000G023082F00LogP4_exact hBridge19
theorem q11EdgeS000G023082F00LogP6_exact : (q11EdgeS000G023082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082F00LogP6 := by
  have hBridge1 : q11EdgeS000G023082F00LogP6 = N3.frac (159085220795050265192829979505716966439842961690251373081627951954674329832756858535139032497196220274278671625547119140625) (1058521221697528880614459437560148110675127987541005014817992988319287487738516236043771995037444151773843214390660574542058187214870663208721) := rfl
  have hBridge2 : q11EdgeS000G023082F00LogP5 = N3.frac (683426050823405532012695034109084983222110605446158535895205432319151628010438290792621814746572265625) (3315759132576756221586865591271808053633333560412905550759923113475921050181346772930573070954524686603614378883946649) := rfl
  have hBridge3 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hInt4 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge8 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge10 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge9.trans hBridge8
  have hInt11 : (3315759132576756221586865591271808053633333560412905550759923113475921050181346772930573070954524686603614378883946649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1058521221697528880614459437560148110675127987541005014817992988319287487738516236043771995037444151773843214390660574542058187214870663208721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (683426050823405532012695034109084983222110605446158535895205432319151628010438290792621814746572265625 : Int) * (232776056170790055225 : Int) * (1058521221697528880614459437560148110675127987541005014817992988319287487738516236043771995037444151773843214390660574542058187214870663208721 : Int) = (159085220795050265192829979505716966439842961690251373081627951954674329832756858535139032497196220274278671625547119140625 : Int) * 3315759132576756221586865591271808053633333560412905550759923113475921050181346772930573070954524686603614378883946649 * 319239480123191748259129 := rfl
  have hBridge15 : (q11EdgeS000G023082F00LogP5 * (q11EdgeS000G023082F00LogY ^ 2)) = N3.frac (159085220795050265192829979505716966439842961690251373081627951954674329832756858535139032497196220274278671625547119140625) (1058521221697528880614459437560148110675127987541005014817992988319287487738516236043771995037444151773843214390660574542058187214870663208721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1058521221697528880614459437560148110675127987541005014817992988319287487738516236043771995037444151773843214390660574542058187214870663208721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1058521221697528880614459437560148110675127987541005014817992988319287487738516236043771995037444151773843214390660574542058187214870663208721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (159085220795050265192829979505716966439842961690251373081627951954674329832756858535139032497196220274278671625547119140625 : Int) * 1058521221697528880614459437560148110675127987541005014817992988319287487738516236043771995037444151773843214390660574542058187214870663208721 = (159085220795050265192829979505716966439842961690251373081627951954674329832756858535139032497196220274278671625547119140625 : Int) * 1058521221697528880614459437560148110675127987541005014817992988319287487738516236043771995037444151773843214390660574542058187214870663208721 := rfl
  have hBridge19 : (q11EdgeS000G023082F00LogP5 * (q11EdgeS000G023082F00LogY ^ 2)) = q11EdgeS000G023082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F00LogY ^ 2) 5 q11EdgeS000G023082F00LogP5 q11EdgeS000G023082F00LogP6 q11EdgeS000G023082F00LogP5_exact hBridge19
def q11EdgeS000G023082F00LogPositive : QI := ⟨((586441164849 : Rat) / 274877906944), ((1172882329699 : Rat) / 549755813888)⟩
theorem q11EdgeS000G023082F00LogPositive_exact : logPos q11EdgeS000G023082F00LogArgument q11EdgeS000G023082F00LogK = q11EdgeS000G023082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082F00LogArgument q11EdgeS000G023082F00LogK q11EdgeS000G023082F00LogDown q11EdgeS000G023082F00LogUp q11EdgeS000G023082F00LogY q11EdgeS000G023082F00LogH0 q11EdgeS000G023082F00LogP6 q11EdgeS000G023082F00LogPositive
    q11EdgeS000G023082F00LogDown_exact q11EdgeS000G023082F00LogUp_exact q11EdgeS000G023082F00LogY_exact q11EdgeS000G023082F00LogH0_exact q11EdgeS000G023082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F00LogDown = N3.frac (290134907179) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G023082F00LogUp = N3.frac (1160539628717) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082F00LogY = N3.frac (15257000235) (565012814123) := rfl
  have hBridge7 : q11EdgeS000G023082F00LogH0 = N3.frac (255375534996192666739416571587134023161781218093657284824112495225485776284277172713364120516478797466381969184165970748) (255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973) := rfl
  have hBridge8 : q11EdgeS000G023082F00LogP6 = N3.frac (159085220795050265192829979505716966439842961690251373081627951954674329832756858535139032497196220274278671625547119140625) (1058521221697528880614459437560148110675127987541005014817992988319287487738516236043771995037444151773843214390660574542058187214870663208721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (290134907179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290134907178 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (565012814123 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565012814122 rfl
  have hInt15 : (0 : Int) * 565012814123 ≤ (15257000235 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15257000235 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G023082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15257000235 : Int) * (255375534996192666739416571587134023161781218093657284824112495225485776284277172713364120516478797466381969184165970748 : Int) * (144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679 : Int) = (3896264597450162240548555316467798114355791487473515446570946273321672866758374250892931974360485334317107108442582973981239125780 : Int) * 565012814123 * 255313453208410229062188650527929220129766684151793727408514079737645920863963701515654126463498400868478307174063891973 := rfl
  have hBridge21 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogH0) = N3.frac (3896264597450162240548555316467798114355791487473515446570946273321672866758374250892931974360485334317107108442582973981239125780) (144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3896264597450162240548555316467798114355791487473515446570946273321672866758374250892931974360485334317107108442582973981239125780 : Int) * (144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679 : Int) = (7792529194900324481097110632935596228711582974947030893141892546643345733516748501785863948720970668634214216885165947962478251560 : Int) * 1 * 144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogH0)) = N3.frac (7792529194900324481097110632935596228711582974947030893141892546643345733516748501785863948720970668634214216885165947962478251560) (144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1058521221697528880614459437560148110675127987541005014817992988319287487738516236043771995037444151773843214390660574542058187214870663208721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (598078054280236759951041828220295089089235721663740926277969532985162891485401915703617339123884310951187876825855141910916308378686053093034813125566683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15257000235 : Int) * (159085220795050265192829979505716966439842961690251373081627951954674329832756858535139032497196220274278671625547119140625 : Int) * (598078054280236759951041828220295089089235721663740926277969532985162891485401915703617339123884310951187876825855141910916308378686053093034813125566683 : Int) = (2427163251055108782883819317633768940816171179871261196315470337155034959606838901368477974567395369565781457446460228732088623046875 : Int) * 565012814123 * 1058521221697528880614459437560148110675127987541005014817992988319287487738516236043771995037444151773843214390660574542058187214870663208721 := rfl
  have hBridge31 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogP6) = N3.frac (2427163251055108782883819317633768940816171179871261196315470337155034959606838901368477974567395369565781457446460228732088623046875) (598078054280236759951041828220295089089235721663740926277969532985162891485401915703617339123884310951187876825855141910916308378686053093034813125566683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (565012814123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15257000235 : Int) * (15257000235 : Int) * (319239480123191748259129 : Int) = (232776056170790055225 : Int) * 565012814123 * 565012814123 := rfl
  have hBridge36 : (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) = N3.frac (232776056170790055225) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G023082F00LogY ^ 2) = (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogY) := pow_two q11EdgeS000G023082F00LogY
  have hBridge38 : (q11EdgeS000G023082F00LogY ^ 2) = N3.frac (232776056170790055225) (319239480123191748259129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 319239480123191748259129 - (232776056170790055225 : Int) * 1) * (319239480123191748259129 : Int) = (319006704067020958203904 : Int) * 1 * 319239480123191748259129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G023082F00LogY ^ 2)) = N3.frac (319006704067020958203904) (319239480123191748259129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (598078054280236759951041828220295089089235721663740926277969532985162891485401915703617339123884310951187876825855141910916308378686053093034813125566683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (319239480123191748259129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (597641960816157911998392765199155234467012895746056536877950641682837381491324867515803549011187067605733107708810671173166992759714109311105165697220608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (319006704067020958203904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2427163251055108782883819317633768940816171179871261196315470337155034959606838901368477974567395369565781457446460228732088623046875 : Int) * 319239480123191748259129 * (597641960816157911998392765199155234467012895746056536877950641682837381491324867515803549011187067605733107708810671173166992759714109311105165697220608 : Int) = (2427163251055108782883819317633768940816171179871261196315470337155034959606838901368477974567395369565781457446460228732088623046875 : Int) * 598078054280236759951041828220295089089235721663740926277969532985162891485401915703617339123884310951187876825855141910916308378686053093034813125566683 * (319006704067020958203904 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogP6) / ((1 : Rat) - (q11EdgeS000G023082F00LogY ^ 2))) = N3.frac (2427163251055108782883819317633768940816171179871261196315470337155034959606838901368477974567395369565781457446460228732088623046875) (597641960816157911998392765199155234467012895746056536877950641682837381491324867515803549011187067605733107708810671173166992759714109311105165697220608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (597641960816157911998392765199155234467012895746056536877950641682837381491324867515803549011187067605733107708810671173166992759714109311105165697220608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (298820980408078955999196382599577617233506447873028268438975320841418690745662433757901774505593533802866553854405335586583496379857054655552582848610304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2427163251055108782883819317633768940816171179871261196315470337155034959606838901368477974567395369565781457446460228732088623046875 : Int) * (298820980408078955999196382599577617233506447873028268438975320841418690745662433757901774505593533802866553854405335586583496379857054655552582848610304 : Int) = (2427163251055108782883819317633768940816171179871261196315470337155034959606838901368477974567395369565781457446460228732088623046875 : Int) * 1 * 597641960816157911998392765199155234467012895746056536877950641682837381491324867515803549011187067605733107708810671173166992759714109311105165697220608 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogP6) / ((1 : Rat) - (q11EdgeS000G023082F00LogY ^ 2)))) = N3.frac (2427163251055108782883819317633768940816171179871261196315470337155034959606838901368477974567395369565781457446460228732088623046875) (298820980408078955999196382599577617233506447873028268438975320841418690745662433757901774505593533802866553854405335586583496379857054655552582848610304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G023082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G023082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G023082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G023082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160539628717 : Int) * 274877906944 - (290134907179 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G023082F00LogUp - q11EdgeS000G023082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160539628716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (290134907179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1160539628716 : Int) = (1 : Int) * 1099511627776 * (290134907179 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G023082F00LogUp - q11EdgeS000G023082F00LogDown) / q11EdgeS000G023082F00LogDown) = N3.frac (1) (1160539628716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (298820980408078955999196382599577617233506447873028268438975320841418690745662433757901774505593533802866553854405335586583496379857054655552582848610304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7792529194900324481097110632935596228711582974947030893141892546643345733516748501785863948720970668634214216885165947962478251560 : Int) * 298820980408078955999196382599577617233506447873028268438975320841418690745662433757901774505593533802866553854405335586583496379857054655552582848610304 - (2427163251055108782883819317633768940816171179871261196315470337155034959606838901368477974567395369565781457446460228732088623046875 : Int) * 144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679) * (23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408 : Int) = (1242934527405594447172816380232294326638479667296151846509163804282125208696679504823020575188100538540009191188432720124734885878129950471157855968435745 : Int) * 144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679 * 298820980408078955999196382599577617233506447873028268438975320841418690745662433757901774505593533802866553854405335586583496379857054655552582848610304 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogP6) / ((1 : Rat) - (q11EdgeS000G023082F00LogY ^ 2))))) = N3.frac (1242934527405594447172816380232294326638479667296151846509163804282125208696679504823020575188100538540009191188432720124734885878129950471157855968435745) (23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G023082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10971648927413024717301426630100000632753370516883457503223943569559688180644992541960924452271796275530206988710980815967049227356430629957937659904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1242934527405594447172816380232294326638479667296151846509163804282125208696679504823020575188100538540009191188432720124734885878129950471157855968435745 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408) * (10971648927413024717301426630100000632753370516883457503223943569559688180644992541960924452271796275530206988710980815967049227356430629957937659904000000000000000000000 : Int) = (23407579928270286239998018401635597466482749730788402160451823416885329896040250889160803229941017371357644953287484644635093756297446372759948832043067088015427804251029 : Int) * 23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogP6) / ((1 : Rat) - (q11EdgeS000G023082F00LogY ^ 2))))) + ((q11EdgeS000G023082F00LogK : Rat) * L2.lo)) = N3.frac (23407579928270286239998018401635597466482749730788402160451823416885329896040250889160803229941017371357644953287484644635093756297446372759948832043067088015427804251029) (10971648927413024717301426630100000632753370516883457503223943569559688180644992541960924452271796275530206988710980815967049227356430629957937659904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (298820980408078955999196382599577617233506447873028268438975320841418690745662433757901774505593533802866553854405335586583496379857054655552582848610304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7792529194900324481097110632935596228711582974947030893141892546643345733516748501785863948720970668634214216885165947962478251560 : Int) * 298820980408078955999196382599577617233506447873028268438975320841418690745662433757901774505593533802866553854405335586583496379857054655552582848610304 + (2427163251055108782883819317633768940816171179871261196315470337155034959606838901368477974567395369565781457446460228732088623046875 : Int) * 144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679) * (23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408 : Int) = (1242934527405594447546599520894781079202587842211752263394854165982299432929261936744895958967553729350754799271811607037865230324884825695899503917654495 : Int) * 144255372680744746733446248608297078273280213452015479221304096222434935290699890453483338330278557314209275541197059201866600734679 * 298820980408078955999196382599577617233506447873028268438975320841418690745662433757901774505593533802866553854405335586583496379857054655552582848610304 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogP6) / ((1 : Rat) - (q11EdgeS000G023082F00LogY ^ 2))))) = N3.frac (1242934527405594447546599520894781079202587842211752263394854165982299432929261936744895958967553729350754799271811607037865230324884825695899503917654495) (23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160539628716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1242934527405594447546599520894781079202587842211752263394854165982299432929261936744895958967553729350754799271811607037865230324884825695899503917654495 : Int) * 1160539628716 + (1 : Int) * 23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408) * (23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408 : Int) = (1242934527425420755000554418051387622151276529105707164752303949935620029401140182778861792005905522867857188079318500943442640563713398889823852015509983 : Int) * 23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408 * 1160539628716 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogP6) / ((1 : Rat) - (q11EdgeS000G023082F00LogY ^ 2))))) + ((q11EdgeS000G023082F00LogUp - q11EdgeS000G023082F00LogDown) / q11EdgeS000G023082F00LogDown)) = N3.frac (1242934527425420755000554418051387622151276529105707164752303949935620029401140182778861792005905522867857188079318500943442640563713398889823852015509983) (23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G023082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10971648927413024717301426630100000632753370516883457503223943569559688180644992541960924452271796275530206988710980815967049227356430629957937659904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1242934527425420755000554418051387622151276529105707164752303949935620029401140182778861792005905522867857188079318500943442640563713398889823852015509983 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408) * (10971648927413024717301426630100000632753370516883457503223943569559688180644992541960924452271796275530206988710980815967049227356430629957937659904000000000000000000000 : Int) = (23407579928279740160313172326717498794735833544546326120099993952503236633708223442924292445019396528674769943179336969658349070469214122994155405391504024215299175824491 : Int) * 23009215491422079611938121460167476526979996486223176669801099704789239187416007399358436636930702102820724646789210840166929221248993208477548879342993408 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogP6) / ((1 : Rat) - (q11EdgeS000G023082F00LogY ^ 2))))) + ((q11EdgeS000G023082F00LogUp - q11EdgeS000G023082F00LogDown) / q11EdgeS000G023082F00LogDown)) + ((q11EdgeS000G023082F00LogK : Rat) * L2.hi)) = N3.frac (23407579928279740160313172326717498794735833544546326120099993952503236633708223442924292445019396528674769943179336969658349070469214122994155405391504024215299175824491) (10971648927413024717301426630100000632753370516883457503223943569559688180644992541960924452271796275530206988710980815967049227356430629957937659904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10971648927413024717301426630100000632753370516883457503223943569559688180644992541960924452271796275530206988710980815967049227356430629957937659904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345764659396 : Int) * 10971648927413024717301426630100000632753370516883457503223943569559688180644992541960924452271796275530206988710980815967049227356430629957937659904000000000000000000000 ≤ (23407579928270286239998018401635597466482749730788402160451823416885329896040250889160803229941017371357644953287484644635093756297446372759948832043067088015427804251029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3785090438965584575345445448655085715469685783544937366796939167305262170697928243448381764719515468000993259301452352057049971774857426834875621431286453058388312981504 rfl
  have hInt114 : (23407579928270286239998018401635597466482749730788402160451823416885329896040250889160803229941017371357644953287484644635093756297446372759948832043067088015427804251029 : Int) * 1099511627776 < ((2345764659396 : Int)+1) * 10971648927413024717301426630100000632753370516883457503223943569559688180644992541960924452271796275530206988710980815967049227356430629957937659904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7186558488447440141955981181444914917283684733338520136427004402254426009947064298512542687552280807529213729409528463909999255581573203123062038472713546941611687018495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogP6) / ((1 : Rat) - (q11EdgeS000G023082F00LogY ^ 2))))) + ((q11EdgeS000G023082F00LogK : Rat) * L2.lo))) = N3.frac (2345764659396) 1099511627776 := root129_rdn_cert (2345764659396 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10971648927413024717301426630100000632753370516883457503223943569559688180644992541960924452271796275530206988710980815967049227356430629957937659904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345764659398 : Int)-1) * 10971648927413024717301426630100000632753370516883457503223943569559688180644992541960924452271796275530206988710980815967049227356430629957937659904000000000000000000000 < (23407579928279740160313172326717498794735833544546326120099993952503236633708223442924292445019396528674769943179336969658349070469214122994155405391504024215299175824491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3208136826132046944840902363119767639449311757852805741259418704815890800238637489736687997910997868908882356720139075532641067852301495055972507930117893617326296662015 rfl
  have hInt118 : (23407579928279740160313172326717498794735833544546326120099993952503236633708223442924292445019396528674769943179336969658349070469214122994155405391504024215299175824491 : Int) * 1099511627776 ≤ (2345764659398 : Int) * 10971648927413024717301426630100000632753370516883457503223943569559688180644992541960924452271796275530206988710980815967049227356430629957937659904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7763512101280977772460524266980232993304058759030651761964524864743797380406355052224236454360798406621324631990841740434408159504129134901965151973882106382673703337984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogP6) / ((1 : Rat) - (q11EdgeS000G023082F00LogY ^ 2))))) + ((q11EdgeS000G023082F00LogUp - q11EdgeS000G023082F00LogDown) / q11EdgeS000G023082F00LogDown)) + ((q11EdgeS000G023082F00LogK : Rat) * L2.hi))) = N3.frac (2345764659398) 1099511627776 := root129_rup_cert (2345764659398 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G023082F00LogPositive.lo = N3.frac (586441164849) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G023082F00LogPositive.hi = N3.frac (1172882329699) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345764659396 : Int) * 274877906944 = (586441164849 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogP6) / ((1 : Rat) - (q11EdgeS000G023082F00LogY ^ 2))))) + ((q11EdgeS000G023082F00LogK : Rat) * L2.lo))) = q11EdgeS000G023082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345764659398 : Int) * 549755813888 = (1172882329699 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082F00LogY * q11EdgeS000G023082F00LogP6) / ((1 : Rat) - (q11EdgeS000G023082F00LogY ^ 2))))) + ((q11EdgeS000G023082F00LogUp - q11EdgeS000G023082F00LogDown) / q11EdgeS000G023082F00LogDown)) + ((q11EdgeS000G023082F00LogK : Rat) * L2.hi))) = q11EdgeS000G023082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G023082F00LogValue : QI := ⟨((586441164849 : Rat) / 274877906944), ((1172882329699 : Rat) / 549755813888)⟩
theorem q11EdgeS000G023082F00LogValue_exact : logI q11EdgeS000G023082F00LogArgument = q11EdgeS000G023082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082F00LogArgument q11EdgeS000G023082F00LogK q11EdgeS000G023082F00LogPositive q11EdgeS000G023082F00LogValue q11EdgeS000G023082F00LogK_exact q11EdgeS000G023082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F00LogArgument = N3.frac (13202383956324489757565267982059611124990361) (1563515617557413544393917181292284025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt7 : (0 : Int) * 1563515617557413544393917181292284025000000 < (13202383956324489757565267982059611124990361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13202383956324489757565267982059611124990360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082F00LogPositive.lo = N3.frac (586441164849) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G023082F00LogPositive.hi = N3.frac (1172882329699) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G023082F00LogValue.lo = N3.frac (586441164849) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G023082F00LogValue.hi = N3.frac (1172882329699) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (586441164849 : Int) * 274877906944 = (586441164849 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G023082F00LogPositive.lo = q11EdgeS000G023082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1172882329699 : Int) * 549755813888 = (1172882329699 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G023082F00LogPositive.hi = q11EdgeS000G023082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082F00AtanMagnitude : Rat := ((1211047360708069298327 : Rat) / 17200023975000000000)
def q11EdgeS000G023082F00AtanReduced : Rat := ((17200023975000000000 : Rat) / 1211047360708069298327)
def q11EdgeS000G023082F00AtanRatio : Rat := ((17200023975000000000 : Rat) / 1211047360708069298327)
def q11EdgeS000G023082F00AtanDown : Rat := ((15615926323 : Rat) / 1099511627776)
def q11EdgeS000G023082F00AtanUp : Rat := ((3903981581 : Rat) / 274877906944)
def q11EdgeS000G023082F00AtanIndex : Nat := 0
theorem q11EdgeS000G023082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082F00AtanArgument = q11EdgeS000G023082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082F00AtanArgument = N3.frac (1211047360708069298327) (17200023975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17200023975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200023974999999999 rfl
  have hInt5 : (0 : Int) * 17200023975000000000 ≤ (1211047360708069298327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1211047360708069298327 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082F00AtanMagnitude = N3.frac (1211047360708069298327) (17200023975000000000) := rfl
  have hInt8 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1211047360708069298327 : Int) * 17200023975000000000 = (1211047360708069298327 : Int) * 17200023975000000000 := rfl
  have hBridge11 : q11EdgeS000G023082F00AtanArgument = q11EdgeS000G023082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082F00AtanMagnitude = q11EdgeS000G023082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G023082F00AtanMagnitude = N3.frac (1211047360708069298327) (17200023975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17200023975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200023974999999999 rfl
  have hInt5 : (1 : Int) * 17200023975000000000 < (1211047360708069298327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193847336733069298326 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17200023975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1211047360708069298327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1211047360708069298327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 17200023975000000000 * (1211047360708069298327 : Int) = (17200023975000000000 : Int) * 1 * (1211047360708069298327 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082F00AtanMagnitude) = N3.frac (17200023975000000000) (1211047360708069298327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082F00AtanReduced = N3.frac (17200023975000000000) (1211047360708069298327) := rfl
  have hInt14 : (1211047360708069298327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1211047360708069298327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17200023975000000000 : Int) * 1211047360708069298327 = (17200023975000000000 : Int) * 1211047360708069298327 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082F00AtanMagnitude) = q11EdgeS000G023082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082F00AtanIndex_exact : atIdx q11EdgeS000G023082F00AtanReduced = q11EdgeS000G023082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G023082F00AtanReduced = N3.frac (17200023975000000000) (1211047360708069298327) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1211047360708069298327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1211047360708069298326 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (17200023975000000000 : Int) * 8 < (1 : Int) * 1211047360708069298327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073447168908069298326 rfl
  have hBridge13 : q11EdgeS000G023082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082F00AtanIndex]
theorem q11EdgeS000G023082F00AtanRatio_exact : (q11EdgeS000G023082F00AtanReduced - (q11EdgeS000G023082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082F00AtanReduced * ((q11EdgeS000G023082F00AtanIndex : Rat) / 4)) = q11EdgeS000G023082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G023082F00AtanReduced = N3.frac (17200023975000000000) (1211047360708069298327) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1211047360708069298327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1211047360708069298327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((17200023975000000000 : Int) * 1 - (0 : Int) * 1211047360708069298327) * (1211047360708069298327 : Int) = (17200023975000000000 : Int) * 1211047360708069298327 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082F00AtanReduced - ((q11EdgeS000G023082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (17200023975000000000) (1211047360708069298327) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1211047360708069298327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17200023975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1211047360708069298327 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082F00AtanReduced * ((q11EdgeS000G023082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082F00AtanReduced * ((q11EdgeS000G023082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1211047360708069298327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1211047360708069298327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17200023975000000000 : Int) * 1 * (1211047360708069298327 : Int) = (17200023975000000000 : Int) * 1211047360708069298327 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082F00AtanReduced - ((q11EdgeS000G023082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082F00AtanReduced * ((q11EdgeS000G023082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17200023975000000000) (1211047360708069298327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082F00AtanRatio = N3.frac (17200023975000000000) (1211047360708069298327) := rfl
  have hInt35 : (1211047360708069298327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1211047360708069298327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (17200023975000000000 : Int) * 1211047360708069298327 = (17200023975000000000 : Int) * 1211047360708069298327 := rfl
  have hBridge38 : ((q11EdgeS000G023082F00AtanReduced - ((q11EdgeS000G023082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082F00AtanReduced * ((q11EdgeS000G023082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082F00AtanDown_exact : rdn q11EdgeS000G023082F00AtanRatio = q11EdgeS000G023082F00AtanDown := by
  have hBridge1 : q11EdgeS000G023082F00AtanRatio = N3.frac (17200023975000000000) (1211047360708069298327) := rfl
  have hInt2 : 0 < (1211047360708069298327 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15615926323 : Int) * 1211047360708069298327 ≤ (17200023975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57660655347260838379 rfl
  have hInt4 : (17200023975000000000 : Int) * 1099511627776 < ((15615926323 : Int)+1) * 1211047360708069298327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1153386705360808459947 rfl
  have hBridge5 : (rdn q11EdgeS000G023082F00AtanRatio) = N3.frac (15615926323) 1099511627776 := root129_rdn_cert (15615926323 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15615926323 : Int) * 1099511627776 = (15615926323 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082F00AtanRatio) = q11EdgeS000G023082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082F00AtanUp_exact : rup q11EdgeS000G023082F00AtanRatio = q11EdgeS000G023082F00AtanUp := by
  have hBridge1 : q11EdgeS000G023082F00AtanRatio = N3.frac (17200023975000000000) (1211047360708069298327) := rfl
  have hInt2 : 0 < (1211047360708069298327 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15615926324 : Int)-1) * 1211047360708069298327 < (17200023975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57660655347260838378 rfl
  have hInt4 : (17200023975000000000 : Int) * 1099511627776 ≤ (15615926324 : Int) * 1211047360708069298327 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1153386705360808459948 rfl
  have hBridge5 : (rup q11EdgeS000G023082F00AtanRatio) = N3.frac (15615926324) 1099511627776 := root129_rup_cert (15615926324 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082F00AtanUp = N3.frac (3903981581) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15615926324 : Int) * 274877906944 = (3903981581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082F00AtanRatio) = q11EdgeS000G023082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082F00AtanH0 : Rat := ((8946894288914313685452697750482521395011392964755860819529995065462378463057141211152128638722775037808751165894103846846253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G023082F00AtanH1 : Rat := ((2466766484701613727810687228564930700404894404172802742195178753800977592584388401065531180857461403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G023082F00AtanH2 : Rat := ((1224248626737197882877923933511672950858790031665374296637425666923016712413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G023082F00AtanH3 : Rat := ((144665965840898743526157205534755158839962595617199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G023082F00AtanH4 : Rat := ((13295989301366592643064975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G023082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082F00AtanP1 : Rat := ((243857154925364300329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G023082F00AtanP2 : Rat := ((59466312008293126239161495655379709508241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G023082F00AtanP3 : Rat := ((14501285660246388367144825284746009296804008000030701624511289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G023082F00AtanP4 : Rat := ((3536242263867667264855504180877577461008105776092688969567828395696358622046914081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G023082F00AtanP5 : Rat := ((862337977593598720124370386772298019678296373899190452817637906311249358627221573298694676378143032649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G023082F00AtanP6 : Rat := ((210287285800067531790596847317249735935780022926655464428002611786690094583337315839950966805326175482371632181528088441521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G023082F00AtanH6_exact : hsum (-q11EdgeS000G023082F00AtanDown ^ 2) 6 0 = q11EdgeS000G023082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge8 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (-243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082F00AtanH5_exact : hsum (-q11EdgeS000G023082F00AtanDown ^ 2) 5 1 = q11EdgeS000G023082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge8 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (-243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-243857154925364300329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH6)) = q11EdgeS000G023082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F00AtanDown ^ 2) 5 0 q11EdgeS000G023082F00AtanH6 q11EdgeS000G023082F00AtanH5 q11EdgeS000G023082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_805251a50935d84b : q11EdgeS000G023082F00AtanH4 = N3.frac (13295989301366592643064975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanH4_exact : hsum (-q11EdgeS000G023082F00AtanDown ^ 2) 4 2 = q11EdgeS000G023082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge8 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (-243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F00AtanH4 = N3.frac (13295989301366592643064975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_805251a50935d84b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-243857154925364300329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-243857154925364300329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH5) = N3.frac (-243857154925364300329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-243857154925364300329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295989301366592643064975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH5)) = N3.frac (13295989301366592643064975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295989301366592643064975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295989301366592643064975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH5)) = q11EdgeS000G023082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F00AtanDown ^ 2) 4 1 q11EdgeS000G023082F00AtanH5 q11EdgeS000G023082F00AtanH4 q11EdgeS000G023082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1484ab6c29454fbe : q11EdgeS000G023082F00AtanH3 = N3.frac (144665965840898743526157205534755158839962595617199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanH3_exact : hsum (-q11EdgeS000G023082F00AtanDown ^ 2) 3 3 = q11EdgeS000G023082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge8 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (-243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F00AtanH3 = N3.frac (144665965840898743526157205534755158839962595617199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1484ab6c29454fbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F00AtanH4 = N3.frac (13295989301366592643064975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_805251a50935d84b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-243857154925364300329 : Int) * (13295989301366592643064975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3242322122949339429656129165265729424960876775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH4) = N3.frac (-3242322122949339429656129165265729424960876775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3242322122949339429656129165265729424960876775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144665965840898743526157205534755158839962595617199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH4)) = N3.frac (144665965840898743526157205534755158839962595617199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144665965840898743526157205534755158839962595617199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144665965840898743526157205534755158839962595617199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH4)) = q11EdgeS000G023082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F00AtanDown ^ 2) 3 2 q11EdgeS000G023082F00AtanH4 q11EdgeS000G023082F00AtanH3 q11EdgeS000G023082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_53813bdabc66b7a1 : q11EdgeS000G023082F00AtanH2 = N3.frac (1224248626737197882877923933511672950858790031665374296637425666923016712413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanH2_exact : hsum (-q11EdgeS000G023082F00AtanDown ^ 2) 2 4 = q11EdgeS000G023082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge8 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (-243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F00AtanH2 = N3.frac (1224248626737197882877923933511672950858790031665374296637425666923016712413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53813bdabc66b7a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F00AtanH3 = N3.frac (144665965840898743526157205534755158839962595617199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1484ab6c29454fbe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-243857154925364300329 : Int) * (144665965840898743526157205534755158839962595617199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-35277830844491504660246900633916121931261773885928268169486114553758471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH3) = N3.frac (-35277830844491504660246900633916121931261773885928268169486114553758471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-35277830844491504660246900633916121931261773885928268169486114553758471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224248626737197882877923933511672950858790031665374296637425666923016712413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH3)) = N3.frac (1224248626737197882877923933511672950858790031665374296637425666923016712413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224248626737197882877923933511672950858790031665374296637425666923016712413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224248626737197882877923933511672950858790031665374296637425666923016712413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH3)) = q11EdgeS000G023082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F00AtanDown ^ 2) 2 3 q11EdgeS000G023082F00AtanH3 q11EdgeS000G023082F00AtanH2 q11EdgeS000G023082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_88dc1e3f03d8e41f : q11EdgeS000G023082F00AtanH1 = N3.frac (2466766484701613727810687228564930700404894404172802742195178753800977592584388401065531180857461403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanH1_exact : hsum (-q11EdgeS000G023082F00AtanDown ^ 2) 1 5 = q11EdgeS000G023082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge8 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (-243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F00AtanH1 = N3.frac (2466766484701613727810687228564930700404894404172802742195178753800977592584388401065531180857461403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_88dc1e3f03d8e41f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F00AtanH2 = N3.frac (1224248626737197882877923933511672950858790031665374296637425666923016712413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53813bdabc66b7a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-243857154925364300329 : Int) * (1224248626737197882877923933511672950858790031665374296637425666923016712413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-298541787037417355562842060901991961229319149131207093654303233686190692251434210990029554283877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH2) = N3.frac (-298541787037417355562842060901991961229319149131207093654303233686190692251434210990029554283877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-298541787037417355562842060901991961229319149131207093654303233686190692251434210990029554283877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466766484701613727810687228564930700404894404172802742195178753800977592584388401065531180857461403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH2)) = N3.frac (2466766484701613727810687228564930700404894404172802742195178753800977592584388401065531180857461403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466766484701613727810687228564930700404894404172802742195178753800977592584388401065531180857461403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466766484701613727810687228564930700404894404172802742195178753800977592584388401065531180857461403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH2)) = q11EdgeS000G023082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F00AtanDown ^ 2) 1 4 q11EdgeS000G023082F00AtanH2 q11EdgeS000G023082F00AtanH1 q11EdgeS000G023082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_322d9a0f81d985da : q11EdgeS000G023082F00AtanH0 = N3.frac (8946894288914313685452697750482521395011392964755860819529995065462378463057141211152128638722775037808751165894103846846253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanH0_exact : hsum (-q11EdgeS000G023082F00AtanDown ^ 2) 0 6 = q11EdgeS000G023082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge8 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (-243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082F00AtanH0 = N3.frac (8946894288914313685452697750482521395011392964755860819529995065462378463057141211152128638722775037808751165894103846846253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_322d9a0f81d985da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082F00AtanH1 = N3.frac (2466766484701613727810687228564930700404894404172802742195178753800977592584388401065531180857461403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_88dc1e3f03d8e41f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-243857154925364300329 : Int) * (2466766484701613727810687228564930700404894404172802742195178753800977592584388401065531180857461403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-601538656824577705062180507914749541037607397398652428239604950965547231213528239592510392902548116653324991466217701587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH1) = N3.frac (-601538656824577705062180507914749541037607397398652428239604950965547231213528239592510392902548116653324991466217701587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-601538656824577705062180507914749541037607397398652428239604950965547231213528239592510392902548116653324991466217701587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946894288914313685452697750482521395011392964755860819529995065462378463057141211152128638722775037808751165894103846846253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH1)) = N3.frac (8946894288914313685452697750482521395011392964755860819529995065462378463057141211152128638722775037808751165894103846846253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946894288914313685452697750482521395011392964755860819529995065462378463057141211152128638722775037808751165894103846846253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946894288914313685452697750482521395011392964755860819529995065462378463057141211152128638722775037808751165894103846846253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082F00AtanDown ^ 2)) * q11EdgeS000G023082F00AtanH1)) = q11EdgeS000G023082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082F00AtanDown ^ 2) 0 5 q11EdgeS000G023082F00AtanH1 q11EdgeS000G023082F00AtanH0 q11EdgeS000G023082F00AtanH1_exact hBridge33
theorem q11EdgeS000G023082F00AtanP0_exact : (q11EdgeS000G023082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G023082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_178850ae60db0d7f : q11EdgeS000G023082F00AtanP1 = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanP1_exact : (q11EdgeS000G023082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G023082F00AtanP1 = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_178850ae60db0d7f
  have hBridge2 : q11EdgeS000G023082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge10 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (243857154925364300329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F00AtanP0 * (q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243857154925364300329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (243857154925364300329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F00AtanP0 * (q11EdgeS000G023082F00AtanDown ^ 2)) = q11EdgeS000G023082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F00AtanDown ^ 2) 0 q11EdgeS000G023082F00AtanP0 q11EdgeS000G023082F00AtanP1 q11EdgeS000G023082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d43e42a2bada8f5e : q11EdgeS000G023082F00AtanP2 = N3.frac (59466312008293126239161495655379709508241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanP2_exact : (q11EdgeS000G023082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G023082F00AtanP2 = N3.frac (59466312008293126239161495655379709508241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d43e42a2bada8f5e
  have hBridge2 : q11EdgeS000G023082F00AtanP1 = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_178850ae60db0d7f
  have hBridge3 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge10 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243857154925364300329 : Int) * (243857154925364300329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (59466312008293126239161495655379709508241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F00AtanP1 * (q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (59466312008293126239161495655379709508241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59466312008293126239161495655379709508241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (59466312008293126239161495655379709508241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F00AtanP1 * (q11EdgeS000G023082F00AtanDown ^ 2)) = q11EdgeS000G023082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F00AtanDown ^ 2) 1 q11EdgeS000G023082F00AtanP1 q11EdgeS000G023082F00AtanP2 q11EdgeS000G023082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_55264315753b070a : q11EdgeS000G023082F00AtanP3 = N3.frac (14501285660246388367144825284746009296804008000030701624511289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanP3_exact : (q11EdgeS000G023082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G023082F00AtanP3 = N3.frac (14501285660246388367144825284746009296804008000030701624511289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_55264315753b070a
  have hBridge2 : q11EdgeS000G023082F00AtanP2 = N3.frac (59466312008293126239161495655379709508241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d43e42a2bada8f5e
  have hBridge3 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge10 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59466312008293126239161495655379709508241 : Int) * (243857154925364300329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14501285660246388367144825284746009296804008000030701624511289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F00AtanP2 * (q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (14501285660246388367144825284746009296804008000030701624511289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14501285660246388367144825284746009296804008000030701624511289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14501285660246388367144825284746009296804008000030701624511289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F00AtanP2 * (q11EdgeS000G023082F00AtanDown ^ 2)) = q11EdgeS000G023082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F00AtanDown ^ 2) 2 q11EdgeS000G023082F00AtanP2 q11EdgeS000G023082F00AtanP3 q11EdgeS000G023082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4cab658b4e2989ff : q11EdgeS000G023082F00AtanP4 = N3.frac (3536242263867667264855504180877577461008105776092688969567828395696358622046914081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanP4_exact : (q11EdgeS000G023082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G023082F00AtanP4 = N3.frac (3536242263867667264855504180877577461008105776092688969567828395696358622046914081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4cab658b4e2989ff
  have hBridge2 : q11EdgeS000G023082F00AtanP3 = N3.frac (14501285660246388367144825284746009296804008000030701624511289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_55264315753b070a
  have hBridge3 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge10 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14501285660246388367144825284746009296804008000030701624511289 : Int) * (243857154925364300329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3536242263867667264855504180877577461008105776092688969567828395696358622046914081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F00AtanP3 * (q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (3536242263867667264855504180877577461008105776092688969567828395696358622046914081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3536242263867667264855504180877577461008105776092688969567828395696358622046914081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3536242263867667264855504180877577461008105776092688969567828395696358622046914081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F00AtanP3 * (q11EdgeS000G023082F00AtanDown ^ 2)) = q11EdgeS000G023082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F00AtanDown ^ 2) 3 q11EdgeS000G023082F00AtanP3 q11EdgeS000G023082F00AtanP4 q11EdgeS000G023082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9d08fa74b97678f : q11EdgeS000G023082F00AtanP5 = N3.frac (862337977593598720124370386772298019678296373899190452817637906311249358627221573298694676378143032649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanP5_exact : (q11EdgeS000G023082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G023082F00AtanP5 = N3.frac (862337977593598720124370386772298019678296373899190452817637906311249358627221573298694676378143032649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9d08fa74b97678f
  have hBridge2 : q11EdgeS000G023082F00AtanP4 = N3.frac (3536242263867667264855504180877577461008105776092688969567828395696358622046914081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4cab658b4e2989ff
  have hBridge3 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge10 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3536242263867667264855504180877577461008105776092688969567828395696358622046914081 : Int) * (243857154925364300329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (862337977593598720124370386772298019678296373899190452817637906311249358627221573298694676378143032649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F00AtanP4 * (q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (862337977593598720124370386772298019678296373899190452817637906311249358627221573298694676378143032649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (862337977593598720124370386772298019678296373899190452817637906311249358627221573298694676378143032649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (862337977593598720124370386772298019678296373899190452817637906311249358627221573298694676378143032649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F00AtanP4 * (q11EdgeS000G023082F00AtanDown ^ 2)) = q11EdgeS000G023082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F00AtanDown ^ 2) 4 q11EdgeS000G023082F00AtanP4 q11EdgeS000G023082F00AtanP5 q11EdgeS000G023082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3aea089e3678a2c8 : q11EdgeS000G023082F00AtanP6 = N3.frac (210287285800067531790596847317249735935780022926655464428002611786690094583337315839950966805326175482371632181528088441521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanP6_exact : (q11EdgeS000G023082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G023082F00AtanP6 = N3.frac (210287285800067531790596847317249735935780022926655464428002611786690094583337315839950966805326175482371632181528088441521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3aea089e3678a2c8
  have hBridge2 : q11EdgeS000G023082F00AtanP5 = N3.frac (862337977593598720124370386772298019678296373899190452817637906311249358627221573298694676378143032649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9d08fa74b97678f
  have hBridge3 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15615926323 : Int) * (15615926323 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (243857154925364300329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082F00AtanDown ^ 2) = (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanDown) := pow_two q11EdgeS000G023082F00AtanDown
  have hBridge10 : (q11EdgeS000G023082F00AtanDown ^ 2) = N3.frac (243857154925364300329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (862337977593598720124370386772298019678296373899190452817637906311249358627221573298694676378143032649 : Int) * (243857154925364300329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (210287285800067531790596847317249735935780022926655464428002611786690094583337315839950966805326175482371632181528088441521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082F00AtanP5 * (q11EdgeS000G023082F00AtanDown ^ 2)) = N3.frac (210287285800067531790596847317249735935780022926655464428002611786690094583337315839950966805326175482371632181528088441521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210287285800067531790596847317249735935780022926655464428002611786690094583337315839950966805326175482371632181528088441521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (210287285800067531790596847317249735935780022926655464428002611786690094583337315839950966805326175482371632181528088441521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082F00AtanP5 * (q11EdgeS000G023082F00AtanDown ^ 2)) = q11EdgeS000G023082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082F00AtanDown ^ 2) 5 q11EdgeS000G023082F00AtanP5 q11EdgeS000G023082F00AtanP6 q11EdgeS000G023082F00AtanP5_exact hBridge19
def q11EdgeS000G023082F00AtanSeries : QI := ⟨((2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477 : Rat) / (45045 * 2 ^ 520)), ((2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G023082F00AtanShifted : QI := ⟨((2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477 : Rat) / (45045 * 2 ^ 520)), ((2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G023082F00AtanPositive : QI := ⟨((4590393971564309673508327912346587149975323361898903890890392178736290180426539011253020319583317496645009332462441999060595182115116503539657733652850732858951595915423343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4590393971566991771214589902960738552181941072093948943983788091348207309598416614890963695206817890099555621968078679240362217268691355806713744840912680271451090329961405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G023082F00AtanValue : QI := ⟨((855746974855 : Rat) / 549755813888), ((106968371857 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_e848ae95878b9323 : q11EdgeS000G023082F00AtanSeries.lo = N3.frac (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b80aeb22376d54a9 : q11EdgeS000G023082F00AtanSeries.hi = N3.frac (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanSeries_exact : atser q11EdgeS000G023082F00AtanRatio = q11EdgeS000G023082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082F00AtanRatio q11EdgeS000G023082F00AtanDown q11EdgeS000G023082F00AtanUp q11EdgeS000G023082F00AtanH0 q11EdgeS000G023082F00AtanP6 q11EdgeS000G023082F00AtanSeries
    q11EdgeS000G023082F00AtanDown_exact q11EdgeS000G023082F00AtanUp_exact q11EdgeS000G023082F00AtanH0_exact q11EdgeS000G023082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F00AtanDown = N3.frac (15615926323) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082F00AtanUp = N3.frac (3903981581) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G023082F00AtanH0 = N3.frac (8946894288914313685452697750482521395011392964755860819529995065462378463057141211152128638722775037808751165894103846846253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_322d9a0f81d985da
  have hBridge7 : q11EdgeS000G023082F00AtanP6 = N3.frac (210287285800067531790596847317249735935780022926655464428002611786690094583337315839950966805326175482371632181528088441521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3aea089e3678a2c8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15615926323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15615926323 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15615926323 : Int) * (8946894288914313685452697750482521395011392964755860819529995065462378463057141211152128638722775037808751165894103846846253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (139714042035355398172139924973122891803769092283228058240222802430814064007442294492358626766913139812524997571242676092461962756617719 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanH0) = N3.frac (139714042035355398172139924973122891803769092283228058240222802430814064007442294492358626766913139812524997571242676092461962756617719) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15615926323 : Int) * (210287285800067531790596847317249735935780022926655464428002611786690094583337315839950966805326175482371632181528088441521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3283830761717498684866420631902252083364346297557902565313036123712523909047296907613255157564592240316084393451998390657819830057283 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanP6) = N3.frac (3283830761717498684866420631902252083364346297557902565313036123712523909047296907613255157564592240316084393451998390657819830057283) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3283830761717498684866420631902252083364346297557902565313036123712523909047296907613255157564592240316084393451998390657819830057283 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3283830761717498684866420631902252083364346297557902565313036123712523909047296907613255157564592240316084393451998390657819830057283 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanP6) / (13 : Rat)) = N3.frac (3283830761717498684866420631902252083364346297557902565313036123712523909047296907613255157564592240316084393451998390657819830057283) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((139714042035355398172139924973122891803769092283228058240222802430814064007442294492358626766913139812524997571242676092461962756617719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3283830761717498684866420631902252083364346297557902565313036123712523909047296907613255157564592240316084393451998390657819830057283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanH0) - ((q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanP6) / (13 : Rat))) = N3.frac (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((139714042035355398172139924973122891803769092283228058240222802430814064007442294492358626766913139812524997571242676092461962756617719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3283830761717498684866420631902252083364346297557902565313036123712523909047296907613255157564592240316084393451998390657819830057283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2195750866130442114550949198426548107890102770447140305586855323711000713870523817699727828425415238210576109327474578782508652893694821891511521112279092808667 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanH0) + ((q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanP6) / (13 : Rat))) = N3.frac (2195750866130442114550949198426548107890102770447140305586855323711000713870523817699727828425415238210576109327474578782508652893694821891511521112279092808667) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3903981581 : Int) * 1099511627776 - (15615926323 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G023082F00AtanUp - q11EdgeS000G023082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2195750866130442114550949198426548107890102770447140305586855323711000713870523817699727828425415238210576109327474578782508652893694821891511521112279092808667 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanH0) + ((q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G023082F00AtanUp - q11EdgeS000G023082F00AtanDown)) = N3.frac (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082F00AtanSeries.lo = N3.frac (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e848ae95878b9323
  have hBridge52 : q11EdgeS000G023082F00AtanSeries.hi = N3.frac (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b80aeb22376d54a9
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanH0) - ((q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanP6) / (13 : Rat))) = q11EdgeS000G023082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanH0) + ((q11EdgeS000G023082F00AtanDown * q11EdgeS000G023082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G023082F00AtanUp - q11EdgeS000G023082F00AtanDown)) = q11EdgeS000G023082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_79955f63835e3507 : q11EdgeS000G023082F00AtanShifted.lo = N3.frac (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d8c32cc40919005 : q11EdgeS000G023082F00AtanShifted.hi = N3.frac (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanShifted_exact : atanS q11EdgeS000G023082F00AtanReduced = q11EdgeS000G023082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082F00AtanReduced q11EdgeS000G023082F00AtanRatio q11EdgeS000G023082F00AtanIndex q11EdgeS000G023082F00AtanSeries q11EdgeS000G023082F00AtanShifted
    q11EdgeS000G023082F00AtanIndex_exact q11EdgeS000G023082F00AtanRatio_exact q11EdgeS000G023082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F00AtanSeries.lo = N3.frac (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e848ae95878b9323
  have hBridge5 : q11EdgeS000G023082F00AtanSeries.hi = N3.frac (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b80aeb22376d54a9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082F00AtanSeries.lo) = N3.frac (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082F00AtanSeries.hi) = N3.frac (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082F00AtanShifted.lo = N3.frac (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79955f63835e3507
  have hBridge17 : q11EdgeS000G023082F00AtanShifted.hi = N3.frac (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d8c32cc40919005
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082F00AtanSeries.lo) = q11EdgeS000G023082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082F00AtanSeries.hi) = q11EdgeS000G023082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_72703b03176a19f7 : q11EdgeS000G023082F00AtanPositive.lo = N3.frac (4590393971564309673508327912346587149975323361898903890890392178736290180426539011253020319583317496645009332462441999060595182115116503539657733652850732858951595915423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5eff6d41039add3 : q11EdgeS000G023082F00AtanPositive.hi = N3.frac (4590393971566991771214589902960738552181941072093948943983788091348207309598416614890963695206817890099555621968078679240362217268691355806713744840912680271451090329961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082F00AtanPositive_exact : atanP q11EdgeS000G023082F00AtanMagnitude = q11EdgeS000G023082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082F00AtanMagnitude q11EdgeS000G023082F00AtanReduced q11EdgeS000G023082F00AtanShifted q11EdgeS000G023082F00AtanPositive
    q11EdgeS000G023082F00AtanReduced_exact q11EdgeS000G023082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F00AtanMagnitude = N3.frac (1211047360708069298327) (17200023975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17200023975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200023974999999999 rfl
  have hInt7 : (1 : Int) * 17200023975000000000 < (1211047360708069298327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193847336733069298326 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082F00AtanShifted.lo = N3.frac (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79955f63835e3507
  have hBridge24 : q11EdgeS000G023082F00AtanShifted.hi = N3.frac (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d8c32cc40919005
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2195750866271061277999933068489132155106135946689585908923198949201451439116848687674864170783734426623071105168368982894872414222020275955985061923900933786587 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4590393971564309673508327912346587149975323361898903890890392178736290180426539011253020319583317496645009332462441999060595182115116503539657733652850732858951595915423343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082F00AtanShifted.hi) = N3.frac (4590393971564309673508327912346587149975323361898903890890392178736290180426539011253020319583317496645009332462441999060595182115116503539657733652850732858951595915423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2195750866130442114550926441479369405624216646152161222979917608791158637605746198359390500634725540443006349469232656158283262428848199542664262420856795837477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4590393971566991771214589902960738552181941072093948943983788091348207309598416614890963695206817890099555621968078679240362217268691355806713744840912680271451090329961405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082F00AtanShifted.lo) = N3.frac (4590393971566991771214589902960738552181941072093948943983788091348207309598416614890963695206817890099555621968078679240362217268691355806713744840912680271451090329961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082F00AtanPositive.lo = N3.frac (4590393971564309673508327912346587149975323361898903890890392178736290180426539011253020319583317496645009332462441999060595182115116503539657733652850732858951595915423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72703b03176a19f7
  have hBridge46 : q11EdgeS000G023082F00AtanPositive.hi = N3.frac (4590393971566991771214589902960738552181941072093948943983788091348207309598416614890963695206817890099555621968078679240362217268691355806713744840912680271451090329961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5eff6d41039add3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4590393971564309673508327912346587149975323361898903890890392178736290180426539011253020319583317496645009332462441999060595182115116503539657733652850732858951595915423343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4590393971564309673508327912346587149975323361898903890890392178736290180426539011253020319583317496645009332462441999060595182115116503539657733652850732858951595915423343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082F00AtanShifted.hi) = q11EdgeS000G023082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4590393971566991771214589902960738552181941072093948943983788091348207309598416614890963695206817890099555621968078679240362217268691355806713744840912680271451090329961405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4590393971566991771214589902960738552181941072093948943983788091348207309598416614890963695206817890099555621968078679240362217268691355806713744840912680271451090329961405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082F00AtanShifted.lo) = q11EdgeS000G023082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082F00AtanValue_exact : atanI q11EdgeS000G023082F00AtanArgument = q11EdgeS000G023082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082F00AtanArgument q11EdgeS000G023082F00AtanMagnitude q11EdgeS000G023082F00AtanPositive q11EdgeS000G023082F00AtanValue
    q11EdgeS000G023082F00AtanMagnitude_exact q11EdgeS000G023082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F00AtanArgument = N3.frac (1211047360708069298327) (17200023975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17200023975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200023974999999999 rfl
  have hInt7 : (0 : Int) * 17200023975000000000 ≤ (1211047360708069298327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1211047360708069298327 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082F00AtanPositive.lo = N3.frac (4590393971564309673508327912346587149975323361898903890890392178736290180426539011253020319583317496645009332462441999060595182115116503539657733652850732858951595915423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72703b03176a19f7
  have hBridge10 : q11EdgeS000G023082F00AtanPositive.hi = N3.frac (4590393971566991771214589902960738552181941072093948943983788091348207309598416614890963695206817890099555621968078679240362217268691355806713744840912680271451090329961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5eff6d41039add3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1711493949710 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4590393971564309673508327912346587149975323361898903890890392178736290180426539011253020319583317496645009332462441999060595182115116503539657733652850732858951595915423343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2797792677121786479504217563127533218196034877530220958845946791170207846600390808952870708381826028678593857677326170288853568632152652497568189900682573760112748749737951232 rfl
  have hInt13 : (4590393971564309673508327912346587149975323361898903890890392178736290180426539011253020319583317496645009332462441999060595182115116503539657733652850732858951595915423343057 : Int) * 1099511627776 < ((1711493949710 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151204921531847731190665034744450858035937941749976109999550402347599090580580497541467317794581026498639956053192697683350257790035498104175480604586264639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G023082F00AtanPositive.lo) = N3.frac (1711493949710) 1099511627776 := root129_rdn_cert (1711493949710 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1711493949712 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4590393971566991771214589902960738552181941072093948943983788091348207309598416614890963695206817890099555621968078679240362217268691355806713744840912680271451090329961405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2797792693334549477292977146366665957867878834626107921554500069440399767612679791169649208390065615384892595655176424489149703819443222647483977637244167865878453218101428223 rfl
  have hInt17 : (4590393971566991771214589902960738552181941072093948943983788091348207309598416614890963695206817890099555621968078679240362217268691355806713744840912680271451090329961405999 : Int) * 1099511627776 ≤ (1711493949712 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 151204905319084733401905451505318118364093984654089147290997124077407169568291515324688817786341439792341218075342443483054122602744927954259692868024670534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G023082F00AtanPositive.hi) = N3.frac (1711493949712) 1099511627776 := root129_rup_cert (1711493949712 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082F00AtanValue.lo = N3.frac (855746974855) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G023082F00AtanValue.hi = N3.frac (106968371857) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711493949710 : Int) * 549755813888 = (855746974855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082F00AtanPositive.lo) = q11EdgeS000G023082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711493949712 : Int) * 68719476736 = (106968371857 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082F00AtanPositive.hi) = q11EdgeS000G023082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082F00 : EV := ⟨⟨((141905646755 : Rat) / 549755813888), ((141905646757 : Rat) / 549755813888)⟩, ⟨((586441164849 : Rat) / 549755813888), ((1172882329699 : Rat) / 1099511627776)⟩, ⟨((855746974855 : Rat) / 549755813888), ((106968371857 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G023082F00AtU_exact : edge q11EdgeS000G023082F00U q11EdgeS000G023082Y = q11EdgeS000G023082F00 := by
  refine q11Edge082_exact q11EdgeS000G023082F00U q11EdgeS000G023082Y q11EdgeS000G023082F00LogArgument q11EdgeS000G023082F00AtanArgument q11EdgeS000G023082F00LogValue q11EdgeS000G023082F00AtanValue q11EdgeS000G023082F00
    q11EdgeS000G023082F00LogArgument_exact q11EdgeS000G023082F00AtanArgument_exact q11EdgeS000G023082F00LogValue_exact q11EdgeS000G023082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082F00U = N3.frac (3633142082124207894981) (1250406181029753845000) := rfl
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
  have hInt18 : (0 : Int) * 1250406181029753845000 ≤ (3633142082124207894981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633142082124207894981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082F00LogValue.lo = N3.frac (586441164849) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G023082F00LogValue.hi = N3.frac (1172882329699) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (586441164849 : Int) * (549755813888 : Int) = (586441164849 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.lo) = N3.frac (586441164849) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1172882329699 : Int) * (1099511627776 : Int) = (1172882329699 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.hi) = N3.frac (1172882329699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082F00AtanValue.lo = N3.frac (855746974855) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G023082F00AtanValue.hi = N3.frac (106968371857) (68719476736) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((586441164849 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36685350961 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.lo) - (1 : Rat)) = N3.frac (36685350961) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687418067742598191002272399360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633142082124207894981 : Int) * (36685350961 : Int) * (687418067742598191002272399360000 : Int) = (133283092373904851021505015426741 : Int) * 1250406181029753845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.lo) - (1 : Rat))) = N3.frac (133283092373904851021505015426741) (687418067742598191002272399360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (855746974855 : Int) * (2148181461695619346882101248 : Int) = (137989392037872395143359375 : Int) * 250081236205950769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082F00AtanValue.lo) = N3.frac (137989392037872395143359375) (2148181461695619346882101248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687418067742598191002272399360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687418067742598191002272399360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((133283092373904851021505015426741 : Int) * 2148181461695619346882101248 + (137989392037872395143359375 : Int) * 687418067742598191002272399360000) * (687418067742598191002272399360000 : Int) = (177439697826024017467380015426741 : Int) * 687418067742598191002272399360000 * 2148181461695619346882101248 := rfl
  have hBridge57 : ((q11EdgeS000G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F00AtanValue.lo)) = N3.frac (177439697826024017467380015426741) (687418067742598191002272399360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1172882329699 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73370701923 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.hi) - (1 : Rat)) = N3.frac (73370701923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374836135485196382004544798720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633142082124207894981 : Int) * (73370701923 : Int) * (1374836135485196382004544798720000 : Int) = (266566184751442844125134238748463 : Int) * 1250406181029753845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.hi) - (1 : Rat))) = N3.frac (266566184751442844125134238748463) (1374836135485196382004544798720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268522682711952418360262656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (106968371857 : Int) * (268522682711952418360262656 : Int) = (17248674004754205671015625 : Int) * 250081236205950769 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082F00AtanValue.hi) = N3.frac (17248674004754205671015625) (268522682711952418360262656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374836135485196382004544798720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268522682711952418360262656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374836135485196382004544798720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((266566184751442844125134238748463 : Int) * 268522682711952418360262656 + (17248674004754205671015625 : Int) * 1374836135485196382004544798720000) * (1374836135485196382004544798720000 : Int) = (354879395655784377160734238748463 : Int) * 1374836135485196382004544798720000 * 268522682711952418360262656 := rfl
  have hBridge77 : ((q11EdgeS000G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F00AtanValue.hi)) = N3.frac (354879395655784377160734238748463) (1374836135485196382004544798720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687418067742598191002272399360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (283811293510 : Int) * 687418067742598191002272399360000 ≤ (177439697826024017467380015426741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 601637583089084732095092035158016 rfl
  have hInt80 : (177439697826024017467380015426741 : Int) * 1099511627776 < ((283811293510 : Int)+1) * 687418067742598191002272399360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85780484653513458907180364201983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F00AtanValue.lo))) = N3.frac (283811293510) 1099511627776 := root129_rdn_cert (283811293510 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374836135485196382004544798720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((283811293514 : Int)-1) * 1374836135485196382004544798720000 < (354879395655784377160734238748463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1186918482531684868179339444748287 rfl
  have hInt84 : (354879395655784377160734238748463 : Int) * 1099511627776 ≤ (283811293514 : Int) * 1374836135485196382004544798720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187917652953511513825205353971712 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F00AtanValue.hi))) = N3.frac (283811293514) 1099511627776 := root129_rup_cert (283811293514 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082F00.g.lo = N3.frac (141905646755) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (283811293510 : Int) * 549755813888 = (141905646755 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F00AtanValue.lo))) = q11EdgeS000G023082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082F00.g.hi = N3.frac (141905646757) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (283811293514 : Int) * 549755813888 = (141905646757 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082F00AtanValue.hi))) = q11EdgeS000G023082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082F00.l.lo = N3.frac (586441164849) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (586441164849 : Int) * 549755813888 = (586441164849 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.lo) = q11EdgeS000G023082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082F00.l.hi = N3.frac (1172882329699) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1172882329699 : Int) * 1099511627776 = (1172882329699 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082F00LogValue.hi) = q11EdgeS000G023082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082F00.a.lo = N3.frac (855746974855) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855746974855 : Int) * 549755813888 = (855746974855 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G023082F00AtanValue.lo = q11EdgeS000G023082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082F00.a.hi = N3.frac (106968371857) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106968371857 : Int) * 68719476736 = (106968371857 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G023082F00AtanValue.hi = q11EdgeS000G023082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082F00_exact : edge (q11EdgeS000G023082X + frequencyEdge 0) q11EdgeS000G023082Y = q11EdgeS000G023082F00 := by
  rw [q11EdgeS000G023082F00U_exact]
  exact q11EdgeS000G023082F00AtU_exact

end Li2Lean.P0.Q11Data
end
