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
def q11EdgeS000G023082E2U : Rat := ((507126629549823282481 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082E2LogArgument : Rat := ((259839985821228870088539215056181521515361 : Rat) / 1563515617557413544393917181292284025000000)
def q11EdgeS000G023082E2AtanArgument : Rat := ((507126629549823282481 : Rat) / 51600071925000000000)
theorem q11EdgeS000G023082E2U_exact : q11EdgeS000G023082X - 2 = q11EdgeS000G023082E2U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 1 - (2 : Int) * 1250406181029753845000) * (1250406181029753845000 : Int) = (507126629549823282481 : Int) * 1250406181029753845000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082X - (2 : Rat)) = N3.frac (507126629549823282481) (1250406181029753845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082E2U = N3.frac (507126629549823282481) (1250406181029753845000) := rfl
  have hInt9 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (507126629549823282481 : Int) * 1250406181029753845000 = (507126629549823282481 : Int) * 1250406181029753845000 := rfl
  have hBridge12 : (q11EdgeS000G023082X - (2 : Rat)) = q11EdgeS000G023082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082E2LogArgument_exact : q11EdgeS000G023082E2U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082E2LogArgument := by
  have hBridge1 : q11EdgeS000G023082E2U = N3.frac (507126629549823282481) (1250406181029753845000) := rfl
  have hInt2 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507126629549823282481 : Int) * (507126629549823282481 : Int) * (1563515617557413544393917181292284025000000 : Int) = (257177418398563696882914215056181521515361 : Int) * 1250406181029753845000 * 1250406181029753845000 := rfl
  have hBridge6 : (q11EdgeS000G023082E2U * q11EdgeS000G023082E2U) = N3.frac (257177418398563696882914215056181521515361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2U ^ 2) = (q11EdgeS000G023082E2U * q11EdgeS000G023082E2U) := pow_two q11EdgeS000G023082E2U
  have hBridge8 : (q11EdgeS000G023082E2U ^ 2) = N3.frac (257177418398563696882914215056181521515361) (1563515617557413544393917181292284025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((257177418398563696882914215056181521515361 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 1563515617557413544393917181292284025000000) * (1563515617557413544393917181292284025000000 : Int) = (259839985821228870088539215056181521515361 : Int) * 1563515617557413544393917181292284025000000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082E2U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (259839985821228870088539215056181521515361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082E2LogArgument = N3.frac (259839985821228870088539215056181521515361) (1563515617557413544393917181292284025000000) := rfl
  have hInt23 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259839985821228870088539215056181521515361 : Int) * 1563515617557413544393917181292284025000000 = (259839985821228870088539215056181521515361 : Int) * 1563515617557413544393917181292284025000000 := rfl
  have hBridge26 : ((q11EdgeS000G023082E2U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082E2AtanArgument_exact : q11EdgeS000G023082E2U / q11EdgeS000G023082Y = q11EdgeS000G023082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G023082E2U = N3.frac (507126629549823282481) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (507126629549823282481 : Int) * 250081236205950769 * (51600071925000000000 : Int) = (507126629549823282481 : Int) * 1250406181029753845000 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082E2U / q11EdgeS000G023082Y) = N3.frac (507126629549823282481) (51600071925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082E2AtanArgument = N3.frac (507126629549823282481) (51600071925000000000) := rfl
  have hInt10 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (507126629549823282481 : Int) * 51600071925000000000 = (507126629549823282481 : Int) * 51600071925000000000 := rfl
  have hBridge13 : (q11EdgeS000G023082E2U / q11EdgeS000G023082Y) = q11EdgeS000G023082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082E2LogK : Int := -3
def q11EdgeS000G023082E2LogDown : Rat := ((730909451913 : Rat) / 549755813888)
def q11EdgeS000G023082E2LogUp : Rat := ((1461818903827 : Rat) / 1099511627776)
def q11EdgeS000G023082E2LogY : Rat := ((181153638025 : Rat) / 1280665265801)
theorem q11EdgeS000G023082E2LogK_exact : logRed q11EdgeS000G023082E2LogArgument = q11EdgeS000G023082E2LogK := by
  have hBridge1 : q11EdgeS000G023082E2LogArgument = N3.frac (259839985821228870088539215056181521515361) (1563515617557413544393917181292284025000000) := rfl
  have hInt2 : (1563515617557413544393917181292284025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-323930135224289266450801438723864019681759 : Int) * 259839985821228870088539215056181521515361 + (53833809396315341738144814569419229414346 : Int) * 1563515617557413544393917181292284025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082E2LogArgument.num = (259839985821228870088539215056181521515361 : Int) ∧ q11EdgeS000G023082E2LogArgument.den = (1563515617557413544393917181292284025000000 : Nat) := N3.canonical hInt2 (-323930135224289266450801438723864019681759) (53833809396315341738144814569419229414346) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 259839985821228870088539215056181521515361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (259839985821228870088539215056181521515361 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 259839985821228870088539215056181521515361 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563515617557413544393917181292284025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563515617557413544393917181292284025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563515617557413544393917181292284025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195439452194676693049239647661535503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (259839985821228870088539215056181521515361 : Int) * 8 * (195439452194676693049239647661535503125000 : Int) = (259839985821228870088539215056181521515361 : Int) * 1563515617557413544393917181292284025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G023082E2LogArgument / pow2z (-3 : Int)) = N3.frac (259839985821228870088539215056181521515361) (195439452194676693049239647661535503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (195439452194676693049239647661535503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195439452194676693049239647661535503124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (259839985821228870088539215056181521515361 : Int) * 3 ≤ (4 : Int) * 195439452194676693049239647661535503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2237851315020161931340945477597447953917 rfl
  have hBridge43 : (q11EdgeS000G023082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (195439452194676693049239647661535503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195439452194676693049239647661535503124999 rfl
  have hInt46 : (2 : Int) * 195439452194676693049239647661535503125000 ≤ (259839985821228870088539215056181521515361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388641053074333224167138349845473558296083 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G023082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G023082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 259839985821228870088539215056181521515361 : Int) - (Nat.log2 1563515617557413544393917181292284025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G023082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G023082E2LogDown_exact : rdn (q11EdgeS000G023082E2LogArgument / pow2z q11EdgeS000G023082E2LogK) = q11EdgeS000G023082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G023082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G023082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G023082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G023082E2LogArgument = N3.frac (259839985821228870088539215056181521515361) (1563515617557413544393917181292284025000000) := rfl
  have hInt11 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195439452194676693049239647661535503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (259839985821228870088539215056181521515361 : Int) * 8 * (195439452194676693049239647661535503125000 : Int) = (259839985821228870088539215056181521515361 : Int) * 1563515617557413544393917181292284025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082E2LogArgument / pow2z q11EdgeS000G023082E2LogK) = N3.frac (259839985821228870088539215056181521515361) (195439452194676693049239647661535503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (195439452194676693049239647661535503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1461818903826 : Int) * 195439452194676693049239647661535503125000 ≤ (259839985821228870088539215056181521515361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15901701984814401067178570118041842017136 rfl
  have hInt19 : (259839985821228870088539215056181521515361 : Int) * 1099511627776 < ((1461818903826 : Int)+1) * 195439452194676693049239647661535503125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179537750209862291982061077543493661107863 rfl
  have hBridge20 : (rdn (q11EdgeS000G023082E2LogArgument / pow2z q11EdgeS000G023082E2LogK)) = N3.frac (1461818903826) 1099511627776 := root129_rdn_cert (1461818903826 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G023082E2LogDown = N3.frac (730909451913) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1461818903826 : Int) * 549755813888 = (730909451913 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G023082E2LogArgument / pow2z q11EdgeS000G023082E2LogK)) = q11EdgeS000G023082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G023082E2LogUp_exact : rup (q11EdgeS000G023082E2LogArgument / pow2z q11EdgeS000G023082E2LogK) = q11EdgeS000G023082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G023082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G023082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G023082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G023082E2LogArgument = N3.frac (259839985821228870088539215056181521515361) (1563515617557413544393917181292284025000000) := rfl
  have hInt18 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195439452194676693049239647661535503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (259839985821228870088539215056181521515361 : Int) * 8 * (195439452194676693049239647661535503125000 : Int) = (259839985821228870088539215056181521515361 : Int) * 1563515617557413544393917181292284025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G023082E2LogArgument / pow2z q11EdgeS000G023082E2LogK) = N3.frac (259839985821228870088539215056181521515361) (195439452194676693049239647661535503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (195439452194676693049239647661535503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1461818903827 : Int)-1) * 195439452194676693049239647661535503125000 < (259839985821228870088539215056181521515361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15901701984814401067178570118041842017135 rfl
  have hInt26 : (259839985821228870088539215056181521515361 : Int) * 1099511627776 ≤ (1461818903827 : Int) * 195439452194676693049239647661535503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179537750209862291982061077543493661107864 rfl
  have hBridge27 : (rup (q11EdgeS000G023082E2LogArgument / pow2z q11EdgeS000G023082E2LogK)) = N3.frac (1461818903827) 1099511627776 := root129_rup_cert (1461818903827 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G023082E2LogUp = N3.frac (1461818903827) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1461818903827 : Int) * 1099511627776 = (1461818903827 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G023082E2LogArgument / pow2z q11EdgeS000G023082E2LogK)) = q11EdgeS000G023082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G023082E2LogY_exact : logCoordinate q11EdgeS000G023082E2LogDown = q11EdgeS000G023082E2LogY := by
  have hBridge1 : q11EdgeS000G023082E2LogDown = N3.frac (730909451913) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((730909451913 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (181153638025 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082E2LogDown - (1 : Rat)) = N3.frac (181153638025) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((730909451913 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1280665265801 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082E2LogDown + (1 : Rat)) = N3.frac (1280665265801) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181153638025 : Int) * 549755813888 * (1280665265801 : Int) = (181153638025 : Int) * 549755813888 * (1280665265801 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082E2LogDown - (1 : Rat)) / (q11EdgeS000G023082E2LogDown + (1 : Rat))) = N3.frac (181153638025) (1280665265801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082E2LogDown = ((q11EdgeS000G023082E2LogDown - (1 : Rat)) / (q11EdgeS000G023082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082E2LogDown = N3.frac (181153638025) (1280665265801) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt23 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181153638025 : Int) * 1280665265801 = (181153638025 : Int) * 1280665265801 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082E2LogDown = q11EdgeS000G023082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082E2LogH0 : Rat := ((8279641868312190683098961569452060980467005779960947934061024689489492208148391126166182795565195023599898861784848724939068 : Rat) / 8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693)
def q11EdgeS000G023082E2LogH1 : Rat := ((1691821799690103366394960667906445459949745948276012800870382654999031252006483412242437114506954631 : Rat) / 5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893)
def q11EdgeS000G023082E2LogH2 : Rat := ((3101750262306094411653846423516092867281955829381790322551530111661749743968 : Rat) / 15286815480135307031302122428804156142211615625722131022025279395177514985465)
def q11EdgeS000G023082E2LogH3 : Rat := ((270516210730150423307111604005732494606775465624399 : Rat) / 1864128119413063150315961784580340885549582983918293)
def q11EdgeS000G023082E2LogH4 : Rat := ((18336488518447840314993236 : Rat) / 162370248779885452036988499)
def q11EdgeS000G023082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082E2LogP1 : Rat := ((32816640569692725900625 : Rat) / 1640103523029145980171601)
def q11EdgeS000G023082E2LogP2 : Rat := ((1076931898280402517548774744084646717375390625 : Rat) / 2689939566252616378522311377460809358657406903201)
def q11EdgeS000G023082E2LogP3 : Rat := ((35341287023904857214188938425727302587415211975126082931914306640625 : Rat) / 4411779359346408955642748175701055163697435967019374032330527963976194801)
def q11EdgeS000G023082E2LogP4 : Rat := ((1159782313533831234934186157290776652320983329506176327539812001031179257138574371337890625 : Rat) / 7235774870091313939277411010705311117468777105053886121571685858702690706003825746292328984046401)
def q11EdgeS000G023082E2LogP5 : Rat := ((38060159322326415106012252862973256286485450707529856479928203608667938302682529648877829683073349094390869140625 : Rat) / 11867419856282525074397740110707211677635347963072184454027646357733521073448086172274766767575396872182669668609326458001)
def q11EdgeS000G023082E2LogP6 : Rat := ((1249006568506025839572785688688674502929901111793318618795292084050639721233553376620197200106689440081489150652751483976840972900390625 : Rat) / 19463797115555010641674845123735140524600071281715158156475220303181416832442120081925156299843892520150916640842803159595863992084397015499429601)
theorem q11EdgeS000G023082E2LogH6_exact : hsum (q11EdgeS000G023082E2LogY ^ 2) 6 0 = q11EdgeS000G023082E2LogH6 := by
  have hBridge1 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt2 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge6 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge8 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082E2LogH5_exact : hsum (q11EdgeS000G023082E2LogY ^ 2) 5 1 = q11EdgeS000G023082E2LogH5 := by
  have hBridge1 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt2 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge6 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge8 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32816640569692725900625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1640103523029145980171601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH6)) = q11EdgeS000G023082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082E2LogY ^ 2) 5 0 q11EdgeS000G023082E2LogH6 q11EdgeS000G023082E2LogH5 q11EdgeS000G023082E2LogH6_exact hBridge32
theorem q11EdgeS000G023082E2LogH4_exact : hsum (q11EdgeS000G023082E2LogY ^ 2) 4 2 = q11EdgeS000G023082E2LogH4 := by
  have hBridge1 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt2 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge6 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge8 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E2LogH4 = N3.frac (18336488518447840314993236) (162370248779885452036988499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18041138753320605781887611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32816640569692725900625 : Int) * (1 : Int) * (18041138753320605781887611 : Int) = (32816640569692725900625 : Int) * 1640103523029145980171601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH5) = N3.frac (32816640569692725900625) (18041138753320605781887611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18041138753320605781887611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162370248779885452036988499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18041138753320605781887611 + (32816640569692725900625 : Int) * 9) * (162370248779885452036988499 : Int) = (18336488518447840314993236 : Int) * 9 * 18041138753320605781887611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH5)) = N3.frac (18336488518447840314993236) (162370248779885452036988499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162370248779885452036988499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162370248779885452036988499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18336488518447840314993236 : Int) * 162370248779885452036988499 = (18336488518447840314993236 : Int) * 162370248779885452036988499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH5)) = q11EdgeS000G023082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082E2LogY ^ 2) 4 1 q11EdgeS000G023082E2LogH5 q11EdgeS000G023082E2LogH4 q11EdgeS000G023082E2LogH5_exact hBridge32
theorem q11EdgeS000G023082E2LogH3_exact : hsum (q11EdgeS000G023082E2LogY ^ 2) 3 3 = q11EdgeS000G023082E2LogH3 := by
  have hBridge1 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt2 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge6 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge8 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E2LogH3 = N3.frac (270516210730150423307111604005732494606775465624399) (1864128119413063150315961784580340885549582983918293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082E2LogH4 = N3.frac (18336488518447840314993236) (162370248779885452036988499) := rfl
  have hInt19 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162370248779885452036988499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (266304017059009021473708826368620126507083283416899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32816640569692725900625 : Int) * (18336488518447840314993236 : Int) * (266304017059009021473708826368620126507083283416899 : Int) = (601741953020200261914682519587481157098883172500 : Int) * 1640103523029145980171601 * 162370248779885452036988499 := rfl
  have hBridge23 : ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH4) = N3.frac (601741953020200261914682519587481157098883172500) (266304017059009021473708826368620126507083283416899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (266304017059009021473708826368620126507083283416899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1864128119413063150315961784580340885549582983918293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 266304017059009021473708826368620126507083283416899 + (601741953020200261914682519587481157098883172500 : Int) * 7) * (1864128119413063150315961784580340885549582983918293 : Int) = (270516210730150423307111604005732494606775465624399 : Int) * 7 * 266304017059009021473708826368620126507083283416899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH4)) = N3.frac (270516210730150423307111604005732494606775465624399) (1864128119413063150315961784580340885549582983918293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1864128119413063150315961784580340885549582983918293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1864128119413063150315961784580340885549582983918293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (270516210730150423307111604005732494606775465624399 : Int) * 1864128119413063150315961784580340885549582983918293 = (270516210730150423307111604005732494606775465624399 : Int) * 1864128119413063150315961784580340885549582983918293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH4)) = q11EdgeS000G023082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082E2LogY ^ 2) 3 2 q11EdgeS000G023082E2LogH4 q11EdgeS000G023082E2LogH3 q11EdgeS000G023082E2LogH4_exact hBridge32
theorem q11EdgeS000G023082E2LogH2_exact : hsum (q11EdgeS000G023082E2LogY ^ 2) 2 4 = q11EdgeS000G023082E2LogH2 := by
  have hBridge1 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt2 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge6 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge8 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E2LogH2 = N3.frac (3101750262306094411653846423516092867281955829381790322551530111661749743968) (15286815480135307031302122428804156142211615625722131022025279395177514985465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082E2LogH3 = N3.frac (270516210730150423307111604005732494606775465624399) (1864128119413063150315961784580340885549582983918293) := rfl
  have hInt19 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1864128119413063150315961784580340885549582983918293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3057363096027061406260424485760831228442323125144426204405055879035502997093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32816640569692725900625 : Int) * (270516210730150423307111604005732494606775465624399 : Int) * (3057363096027061406260424485760831228442323125144426204405055879035502997093 : Int) = (8877433255806601078684387551052327767926540847472823629294846525249349375 : Int) * 1640103523029145980171601 * 1864128119413063150315961784580340885549582983918293 := rfl
  have hBridge23 : ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH3) = N3.frac (8877433255806601078684387551052327767926540847472823629294846525249349375) (3057363096027061406260424485760831228442323125144426204405055879035502997093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3057363096027061406260424485760831228442323125144426204405055879035502997093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15286815480135307031302122428804156142211615625722131022025279395177514985465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3057363096027061406260424485760831228442323125144426204405055879035502997093 + (8877433255806601078684387551052327767926540847472823629294846525249349375 : Int) * 5) * (15286815480135307031302122428804156142211615625722131022025279395177514985465 : Int) = (3101750262306094411653846423516092867281955829381790322551530111661749743968 : Int) * 5 * 3057363096027061406260424485760831228442323125144426204405055879035502997093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH3)) = N3.frac (3101750262306094411653846423516092867281955829381790322551530111661749743968) (15286815480135307031302122428804156142211615625722131022025279395177514985465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15286815480135307031302122428804156142211615625722131022025279395177514985465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15286815480135307031302122428804156142211615625722131022025279395177514985465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3101750262306094411653846423516092867281955829381790322551530111661749743968 : Int) * 15286815480135307031302122428804156142211615625722131022025279395177514985465 = (3101750262306094411653846423516092867281955829381790322551530111661749743968 : Int) * 15286815480135307031302122428804156142211615625722131022025279395177514985465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH3)) = q11EdgeS000G023082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082E2LogY ^ 2) 2 3 q11EdgeS000G023082E2LogH3 q11EdgeS000G023082E2LogH2 q11EdgeS000G023082E2LogH3_exact hBridge32
theorem q11EdgeS000G023082E2LogH1_exact : hsum (q11EdgeS000G023082E2LogY ^ 2) 1 5 = q11EdgeS000G023082E2LogH1 := by
  have hBridge1 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt2 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge6 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge8 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E2LogH1 = N3.frac (1691821799690103366394960667906445459949745948276012800870382654999031252006483412242437114506954631) (5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082E2LogH2 = N3.frac (3101750262306094411653846423516092867281955829381790322551530111661749743968) (15286815480135307031302122428804156142211615625722131022025279395177514985465) := rfl
  have hInt19 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15286815480135307031302122428804156142211615625722131022025279395177514985465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32816640569692725900625 : Int) * (3101750262306094411653846423516092867281955829381790322551530111661749743968 : Int) * (5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 : Int) = (20357804699009846421878724433518591814458437008565106787323221638709698919599664848909119192236000 : Int) * 1640103523029145980171601 * 15286815480135307031302122428804156142211615625722131022025279395177514985465 := rfl
  have hBridge23 : ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH2) = N3.frac (20357804699009846421878724433518591814458437008565106787323221638709698919599664848909119192236000) (5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 + (20357804699009846421878724433518591814458437008565106787323221638709698919599664848909119192236000 : Int) * 3) * (5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 : Int) = (1691821799690103366394960667906445459949745948276012800870382654999031252006483412242437114506954631 : Int) * 3 * 5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH2)) = N3.frac (1691821799690103366394960667906445459949745948276012800870382654999031252006483412242437114506954631) (5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1691821799690103366394960667906445459949745948276012800870382654999031252006483412242437114506954631 : Int) * 5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 = (1691821799690103366394960667906445459949745948276012800870382654999031252006483412242437114506954631 : Int) * 5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH2)) = q11EdgeS000G023082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082E2LogY ^ 2) 1 4 q11EdgeS000G023082E2LogH2 q11EdgeS000G023082E2LogH1 q11EdgeS000G023082E2LogH2_exact hBridge32
theorem q11EdgeS000G023082E2LogH0_exact : hsum (q11EdgeS000G023082E2LogY ^ 2) 0 6 = q11EdgeS000G023082E2LogH0 := by
  have hBridge1 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt2 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge6 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge8 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E2LogH0 = N3.frac (8279641868312190683098961569452060980467005779960947934061024689489492208148391126166182795565195023599898861784848724939068) (8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082E2LogH1 = N3.frac (1691821799690103366394960667906445459949745948276012800870382654999031252006483412242437114506954631) (5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893) := rfl
  have hInt19 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32816640569692725900625 : Int) * (1691821799690103366394960667906445459949745948276012800870382654999031252006483412242437114506954631 : Int) * (8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 : Int) = (55519907908400806541327672731963287865709641551924107419865763580162104248867408779769425635444991177308781438585489544375 : Int) * 1640103523029145980171601 * 5014391984973280559919245830418780604405862533802343082249178300080964659260651242180583985944155893 := rfl
  have hBridge23 : ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH1) = N3.frac (55519907908400806541327672731963287865709641551924107419865763580162104248867408779769425635444991177308781438585489544375) (8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 + (55519907908400806541327672731963287865709641551924107419865763580162104248867408779769425635444991177308781438585489544375 : Int) * 1) * (8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 : Int) = (8279641868312190683098961569452060980467005779960947934061024689489492208148391126166182795565195023599898861784848724939068 : Int) * 1 * 8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH1)) = N3.frac (8279641868312190683098961569452060980467005779960947934061024689489492208148391126166182795565195023599898861784848724939068) (8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8279641868312190683098961569452060980467005779960947934061024689489492208148391126166182795565195023599898861784848724939068 : Int) * 8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 = (8279641868312190683098961569452060980467005779960947934061024689489492208148391126166182795565195023599898861784848724939068 : Int) * 8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082E2LogY ^ 2) * q11EdgeS000G023082E2LogH1)) = q11EdgeS000G023082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082E2LogY ^ 2) 0 5 q11EdgeS000G023082E2LogH1 q11EdgeS000G023082E2LogH0 q11EdgeS000G023082E2LogH1_exact hBridge32
theorem q11EdgeS000G023082E2LogP0_exact : (q11EdgeS000G023082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082E2LogP0 := by
  have hBridge1 : q11EdgeS000G023082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082E2LogP1_exact : (q11EdgeS000G023082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082E2LogP1 := by
  have hBridge1 : q11EdgeS000G023082E2LogP1 = N3.frac (32816640569692725900625) (1640103523029145980171601) := rfl
  have hBridge2 : q11EdgeS000G023082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt4 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge8 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge10 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32816640569692725900625 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1 * 1640103523029145980171601 := rfl
  have hBridge15 : (q11EdgeS000G023082E2LogP0 * (q11EdgeS000G023082E2LogY ^ 2)) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32816640569692725900625 : Int) * 1640103523029145980171601 = (32816640569692725900625 : Int) * 1640103523029145980171601 := rfl
  have hBridge19 : (q11EdgeS000G023082E2LogP0 * (q11EdgeS000G023082E2LogY ^ 2)) = q11EdgeS000G023082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E2LogY ^ 2) 0 q11EdgeS000G023082E2LogP0 q11EdgeS000G023082E2LogP1 q11EdgeS000G023082E2LogP0_exact hBridge19
theorem q11EdgeS000G023082E2LogP2_exact : (q11EdgeS000G023082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082E2LogP2 := by
  have hBridge1 : q11EdgeS000G023082E2LogP2 = N3.frac (1076931898280402517548774744084646717375390625) (2689939566252616378522311377460809358657406903201) := rfl
  have hBridge2 : q11EdgeS000G023082E2LogP1 = N3.frac (32816640569692725900625) (1640103523029145980171601) := rfl
  have hBridge3 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt4 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge8 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge10 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge9.trans hBridge8
  have hInt11 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2689939566252616378522311377460809358657406903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32816640569692725900625 : Int) * (32816640569692725900625 : Int) * (2689939566252616378522311377460809358657406903201 : Int) = (1076931898280402517548774744084646717375390625 : Int) * 1640103523029145980171601 * 1640103523029145980171601 := rfl
  have hBridge15 : (q11EdgeS000G023082E2LogP1 * (q11EdgeS000G023082E2LogY ^ 2)) = N3.frac (1076931898280402517548774744084646717375390625) (2689939566252616378522311377460809358657406903201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2689939566252616378522311377460809358657406903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2689939566252616378522311377460809358657406903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1076931898280402517548774744084646717375390625 : Int) * 2689939566252616378522311377460809358657406903201 = (1076931898280402517548774744084646717375390625 : Int) * 2689939566252616378522311377460809358657406903201 := rfl
  have hBridge19 : (q11EdgeS000G023082E2LogP1 * (q11EdgeS000G023082E2LogY ^ 2)) = q11EdgeS000G023082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E2LogY ^ 2) 1 q11EdgeS000G023082E2LogP1 q11EdgeS000G023082E2LogP2 q11EdgeS000G023082E2LogP1_exact hBridge19
theorem q11EdgeS000G023082E2LogP3_exact : (q11EdgeS000G023082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082E2LogP3 := by
  have hBridge1 : q11EdgeS000G023082E2LogP3 = N3.frac (35341287023904857214188938425727302587415211975126082931914306640625) (4411779359346408955642748175701055163697435967019374032330527963976194801) := rfl
  have hBridge2 : q11EdgeS000G023082E2LogP2 = N3.frac (1076931898280402517548774744084646717375390625) (2689939566252616378522311377460809358657406903201) := rfl
  have hBridge3 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt4 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge8 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge10 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge9.trans hBridge8
  have hInt11 : (2689939566252616378522311377460809358657406903201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4411779359346408955642748175701055163697435967019374032330527963976194801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1076931898280402517548774744084646717375390625 : Int) * (32816640569692725900625 : Int) * (4411779359346408955642748175701055163697435967019374032330527963976194801 : Int) = (35341287023904857214188938425727302587415211975126082931914306640625 : Int) * 2689939566252616378522311377460809358657406903201 * 1640103523029145980171601 := rfl
  have hBridge15 : (q11EdgeS000G023082E2LogP2 * (q11EdgeS000G023082E2LogY ^ 2)) = N3.frac (35341287023904857214188938425727302587415211975126082931914306640625) (4411779359346408955642748175701055163697435967019374032330527963976194801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4411779359346408955642748175701055163697435967019374032330527963976194801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4411779359346408955642748175701055163697435967019374032330527963976194801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35341287023904857214188938425727302587415211975126082931914306640625 : Int) * 4411779359346408955642748175701055163697435967019374032330527963976194801 = (35341287023904857214188938425727302587415211975126082931914306640625 : Int) * 4411779359346408955642748175701055163697435967019374032330527963976194801 := rfl
  have hBridge19 : (q11EdgeS000G023082E2LogP2 * (q11EdgeS000G023082E2LogY ^ 2)) = q11EdgeS000G023082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E2LogY ^ 2) 2 q11EdgeS000G023082E2LogP2 q11EdgeS000G023082E2LogP3 q11EdgeS000G023082E2LogP2_exact hBridge19
theorem q11EdgeS000G023082E2LogP4_exact : (q11EdgeS000G023082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082E2LogP4 := by
  have hBridge1 : q11EdgeS000G023082E2LogP4 = N3.frac (1159782313533831234934186157290776652320983329506176327539812001031179257138574371337890625) (7235774870091313939277411010705311117468777105053886121571685858702690706003825746292328984046401) := rfl
  have hBridge2 : q11EdgeS000G023082E2LogP3 = N3.frac (35341287023904857214188938425727302587415211975126082931914306640625) (4411779359346408955642748175701055163697435967019374032330527963976194801) := rfl
  have hBridge3 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt4 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge8 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge10 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge9.trans hBridge8
  have hInt11 : (4411779359346408955642748175701055163697435967019374032330527963976194801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7235774870091313939277411010705311117468777105053886121571685858702690706003825746292328984046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35341287023904857214188938425727302587415211975126082931914306640625 : Int) * (32816640569692725900625 : Int) * (7235774870091313939277411010705311117468777105053886121571685858702690706003825746292328984046401 : Int) = (1159782313533831234934186157290776652320983329506176327539812001031179257138574371337890625 : Int) * 4411779359346408955642748175701055163697435967019374032330527963976194801 * 1640103523029145980171601 := rfl
  have hBridge15 : (q11EdgeS000G023082E2LogP3 * (q11EdgeS000G023082E2LogY ^ 2)) = N3.frac (1159782313533831234934186157290776652320983329506176327539812001031179257138574371337890625) (7235774870091313939277411010705311117468777105053886121571685858702690706003825746292328984046401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7235774870091313939277411010705311117468777105053886121571685858702690706003825746292328984046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7235774870091313939277411010705311117468777105053886121571685858702690706003825746292328984046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1159782313533831234934186157290776652320983329506176327539812001031179257138574371337890625 : Int) * 7235774870091313939277411010705311117468777105053886121571685858702690706003825746292328984046401 = (1159782313533831234934186157290776652320983329506176327539812001031179257138574371337890625 : Int) * 7235774870091313939277411010705311117468777105053886121571685858702690706003825746292328984046401 := rfl
  have hBridge19 : (q11EdgeS000G023082E2LogP3 * (q11EdgeS000G023082E2LogY ^ 2)) = q11EdgeS000G023082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E2LogY ^ 2) 3 q11EdgeS000G023082E2LogP3 q11EdgeS000G023082E2LogP4 q11EdgeS000G023082E2LogP3_exact hBridge19
theorem q11EdgeS000G023082E2LogP5_exact : (q11EdgeS000G023082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082E2LogP5 := by
  have hBridge1 : q11EdgeS000G023082E2LogP5 = N3.frac (38060159322326415106012252862973256286485450707529856479928203608667938302682529648877829683073349094390869140625) (11867419856282525074397740110707211677635347963072184454027646357733521073448086172274766767575396872182669668609326458001) := rfl
  have hBridge2 : q11EdgeS000G023082E2LogP4 = N3.frac (1159782313533831234934186157290776652320983329506176327539812001031179257138574371337890625) (7235774870091313939277411010705311117468777105053886121571685858702690706003825746292328984046401) := rfl
  have hBridge3 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt4 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge8 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge10 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge9.trans hBridge8
  have hInt11 : (7235774870091313939277411010705311117468777105053886121571685858702690706003825746292328984046401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11867419856282525074397740110707211677635347963072184454027646357733521073448086172274766767575396872182669668609326458001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1159782313533831234934186157290776652320983329506176327539812001031179257138574371337890625 : Int) * (32816640569692725900625 : Int) * (11867419856282525074397740110707211677635347963072184454027646357733521073448086172274766767575396872182669668609326458001 : Int) = (38060159322326415106012252862973256286485450707529856479928203608667938302682529648877829683073349094390869140625 : Int) * 7235774870091313939277411010705311117468777105053886121571685858702690706003825746292328984046401 * 1640103523029145980171601 := rfl
  have hBridge15 : (q11EdgeS000G023082E2LogP4 * (q11EdgeS000G023082E2LogY ^ 2)) = N3.frac (38060159322326415106012252862973256286485450707529856479928203608667938302682529648877829683073349094390869140625) (11867419856282525074397740110707211677635347963072184454027646357733521073448086172274766767575396872182669668609326458001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11867419856282525074397740110707211677635347963072184454027646357733521073448086172274766767575396872182669668609326458001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11867419856282525074397740110707211677635347963072184454027646357733521073448086172274766767575396872182669668609326458001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38060159322326415106012252862973256286485450707529856479928203608667938302682529648877829683073349094390869140625 : Int) * 11867419856282525074397740110707211677635347963072184454027646357733521073448086172274766767575396872182669668609326458001 = (38060159322326415106012252862973256286485450707529856479928203608667938302682529648877829683073349094390869140625 : Int) * 11867419856282525074397740110707211677635347963072184454027646357733521073448086172274766767575396872182669668609326458001 := rfl
  have hBridge19 : (q11EdgeS000G023082E2LogP4 * (q11EdgeS000G023082E2LogY ^ 2)) = q11EdgeS000G023082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E2LogY ^ 2) 4 q11EdgeS000G023082E2LogP4 q11EdgeS000G023082E2LogP5 q11EdgeS000G023082E2LogP4_exact hBridge19
theorem q11EdgeS000G023082E2LogP6_exact : (q11EdgeS000G023082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082E2LogP6 := by
  have hBridge1 : q11EdgeS000G023082E2LogP6 = N3.frac (1249006568506025839572785688688674502929901111793318618795292084050639721233553376620197200106689440081489150652751483976840972900390625) (19463797115555010641674845123735140524600071281715158156475220303181416832442120081925156299843892520150916640842803159595863992084397015499429601) := rfl
  have hBridge2 : q11EdgeS000G023082E2LogP5 = N3.frac (38060159322326415106012252862973256286485450707529856479928203608667938302682529648877829683073349094390869140625) (11867419856282525074397740110707211677635347963072184454027646357733521073448086172274766767575396872182669668609326458001) := rfl
  have hBridge3 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hInt4 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge8 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge10 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge9.trans hBridge8
  have hInt11 : (11867419856282525074397740110707211677635347963072184454027646357733521073448086172274766767575396872182669668609326458001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19463797115555010641674845123735140524600071281715158156475220303181416832442120081925156299843892520150916640842803159595863992084397015499429601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38060159322326415106012252862973256286485450707529856479928203608667938302682529648877829683073349094390869140625 : Int) * (32816640569692725900625 : Int) * (19463797115555010641674845123735140524600071281715158156475220303181416832442120081925156299843892520150916640842803159595863992084397015499429601 : Int) = (1249006568506025839572785688688674502929901111793318618795292084050639721233553376620197200106689440081489150652751483976840972900390625 : Int) * 11867419856282525074397740110707211677635347963072184454027646357733521073448086172274766767575396872182669668609326458001 * 1640103523029145980171601 := rfl
  have hBridge15 : (q11EdgeS000G023082E2LogP5 * (q11EdgeS000G023082E2LogY ^ 2)) = N3.frac (1249006568506025839572785688688674502929901111793318618795292084050639721233553376620197200106689440081489150652751483976840972900390625) (19463797115555010641674845123735140524600071281715158156475220303181416832442120081925156299843892520150916640842803159595863992084397015499429601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19463797115555010641674845123735140524600071281715158156475220303181416832442120081925156299843892520150916640842803159595863992084397015499429601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19463797115555010641674845123735140524600071281715158156475220303181416832442120081925156299843892520150916640842803159595863992084397015499429601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1249006568506025839572785688688674502929901111793318618795292084050639721233553376620197200106689440081489150652751483976840972900390625 : Int) * 19463797115555010641674845123735140524600071281715158156475220303181416832442120081925156299843892520150916640842803159595863992084397015499429601 = (1249006568506025839572785688688674502929901111793318618795292084050639721233553376620197200106689440081489150652751483976840972900390625 : Int) * 19463797115555010641674845123735140524600071281715158156475220303181416832442120081925156299843892520150916640842803159595863992084397015499429601 := rfl
  have hBridge19 : (q11EdgeS000G023082E2LogP5 * (q11EdgeS000G023082E2LogY ^ 2)) = q11EdgeS000G023082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E2LogY ^ 2) 5 q11EdgeS000G023082E2LogP5 q11EdgeS000G023082E2LogP6 q11EdgeS000G023082E2LogP5_exact hBridge19
def q11EdgeS000G023082E2LogPositive : QI := ⟨((-986606167033 : Rat) / 549755813888), ((-246651541753 : Rat) / 137438953472)⟩
theorem q11EdgeS000G023082E2LogPositive_exact : logPos q11EdgeS000G023082E2LogArgument q11EdgeS000G023082E2LogK = q11EdgeS000G023082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082E2LogArgument q11EdgeS000G023082E2LogK q11EdgeS000G023082E2LogDown q11EdgeS000G023082E2LogUp q11EdgeS000G023082E2LogY q11EdgeS000G023082E2LogH0 q11EdgeS000G023082E2LogP6 q11EdgeS000G023082E2LogPositive
    q11EdgeS000G023082E2LogDown_exact q11EdgeS000G023082E2LogUp_exact q11EdgeS000G023082E2LogY_exact q11EdgeS000G023082E2LogH0_exact q11EdgeS000G023082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E2LogDown = N3.frac (730909451913) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G023082E2LogUp = N3.frac (1461818903827) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082E2LogY = N3.frac (181153638025) (1280665265801) := rfl
  have hBridge7 : q11EdgeS000G023082E2LogH0 = N3.frac (8279641868312190683098961569452060980467005779960947934061024689489492208148391126166182795565195023599898861784848724939068) (8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693) := rfl
  have hBridge8 : q11EdgeS000G023082E2LogP6 = N3.frac (1249006568506025839572785688688674502929901111793318618795292084050639721233553376620197200106689440081489150652751483976840972900390625) (19463797115555010641674845123735140524600071281715158156475220303181416832442120081925156299843892520150916640842803159595863992084397015499429601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (730909451913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730909451912 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1280665265801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280665265800 rfl
  have hInt15 : (0 : Int) * 1280665265801 ≤ (181153638025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181153638025 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G023082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181153638025 : Int) * (8279641868312190683098961569452060980467005779960947934061024689489492208148391126166182795565195023599898861784848724939068 : Int) * (10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093 : Int) = (1499887245988861308700886769405904552445746560518628360682762434860367493515971601555630784143799914593747410834381991346994714652860700 : Int) * 1280665265801 * 8224121960403789876557633896720097692601296138409023826641158925909330103899523717386413369929750032422590080346263235394693 := rfl
  have hBridge21 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogH0) = N3.frac (1499887245988861308700886769405904552445746560518628360682762434860367493515971601555630784143799914593747410834381991346994714652860700) (10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1499887245988861308700886769405904552445746560518628360682762434860367493515971601555630784143799914593747410834381991346994714652860700 : Int) * (10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093 : Int) = (2999774491977722617401773538811809104891493121037256721365524869720734987031943203111261568287599829187494821668763982693989429305721400 : Int) * 1 * 10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogH0)) = N3.frac (2999774491977722617401773538811809104891493121037256721365524869720734987031943203111261568287599829187494821668763982693989429305721400) (10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19463797115555010641674845123735140524600071281715158156475220303181416832442120081925156299843892520150916640842803159595863992084397015499429601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24926608906488994815057899098203772473861036867221289771633091158843860993643263194666640188528048269125549408478742561041759783163009263879388126728552375401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181153638025 : Int) * (1249006568506025839572785688688674502929901111793318618795292084050639721233553376620197200106689440081489150652751483976840972900390625 : Int) * (24926608906488994815057899098203772473861036867221289771633091158843860993643263194666640188528048269125549408478742561041759783163009263879388126728552375401 : Int) = (226262083801987969973265139289608477820810107954851899682735303768257463830030034872771701492245710209612012100313234798622237087786197662353515625 : Int) * 1280665265801 * 19463797115555010641674845123735140524600071281715158156475220303181416832442120081925156299843892520150916640842803159595863992084397015499429601 := rfl
  have hBridge31 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogP6) = N3.frac (226262083801987969973265139289608477820810107954851899682735303768257463830030034872771701492245710209612012100313234798622237087786197662353515625) (24926608906488994815057899098203772473861036867221289771633091158843860993643263194666640188528048269125549408478742561041759783163009263879388126728552375401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1280665265801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (181153638025 : Int) * (181153638025 : Int) * (1640103523029145980171601 : Int) = (32816640569692725900625 : Int) * 1280665265801 * 1280665265801 := rfl
  have hBridge36 : (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) = N3.frac (32816640569692725900625) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G023082E2LogY ^ 2) = (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogY) := pow_two q11EdgeS000G023082E2LogY
  have hBridge38 : (q11EdgeS000G023082E2LogY ^ 2) = N3.frac (32816640569692725900625) (1640103523029145980171601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1640103523029145980171601 - (32816640569692725900625 : Int) * 1) * (1640103523029145980171601 : Int) = (1607286882459453254270976 : Int) * 1 * 1640103523029145980171601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G023082E2LogY ^ 2)) = N3.frac (1607286882459453254270976) (1640103523029145980171601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (24926608906488994815057899098203772473861036867221289771633091158843860993643263194666640188528048269125549408478742561041759783163009263879388126728552375401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1640103523029145980171601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24427855289037607803337309042105349699302208792746990104613788294882142799453698826176447217578364204262107876724752407904533851028349715019194377039329099776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1607286882459453254270976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (226262083801987969973265139289608477820810107954851899682735303768257463830030034872771701492245710209612012100313234798622237087786197662353515625 : Int) * 1640103523029145980171601 * (24427855289037607803337309042105349699302208792746990104613788294882142799453698826176447217578364204262107876724752407904533851028349715019194377039329099776 : Int) = (226262083801987969973265139289608477820810107954851899682735303768257463830030034872771701492245710209612012100313234798622237087786197662353515625 : Int) * 24926608906488994815057899098203772473861036867221289771633091158843860993643263194666640188528048269125549408478742561041759783163009263879388126728552375401 * (1607286882459453254270976 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogP6) / ((1 : Rat) - (q11EdgeS000G023082E2LogY ^ 2))) = N3.frac (226262083801987969973265139289608477820810107954851899682735303768257463830030034872771701492245710209612012100313234798622237087786197662353515625) (24427855289037607803337309042105349699302208792746990104613788294882142799453698826176447217578364204262107876724752407904533851028349715019194377039329099776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24427855289037607803337309042105349699302208792746990104613788294882142799453698826176447217578364204262107876724752407904533851028349715019194377039329099776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12213927644518803901668654521052674849651104396373495052306894147441071399726849413088223608789182102131053938362376203952266925514174857509597188519664549888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (226262083801987969973265139289608477820810107954851899682735303768257463830030034872771701492245710209612012100313234798622237087786197662353515625 : Int) * (12213927644518803901668654521052674849651104396373495052306894147441071399726849413088223608789182102131053938362376203952266925514174857509597188519664549888 : Int) = (226262083801987969973265139289608477820810107954851899682735303768257463830030034872771701492245710209612012100313234798622237087786197662353515625 : Int) * 1 * 24427855289037607803337309042105349699302208792746990104613788294882142799453698826176447217578364204262107876724752407904533851028349715019194377039329099776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogP6) / ((1 : Rat) - (q11EdgeS000G023082E2LogY ^ 2)))) = N3.frac (226262083801987969973265139289608477820810107954851899682735303768257463830030034872771701492245710209612012100313234798622237087786197662353515625) (12213927644518803901668654521052674849651104396373495052306894147441071399726849413088223608789182102131053938362376203952266925514174857509597188519664549888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G023082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G023082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G023082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G023082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1461818903827 : Int) * 549755813888 - (730909451913 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G023082E2LogUp - q11EdgeS000G023082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1461818903826 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (730909451913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1461818903826 : Int) = (1 : Int) * 1099511627776 * (730909451913 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G023082E2LogUp - q11EdgeS000G023082E2LogDown) / q11EdgeS000G023082E2LogDown) = N3.frac (1) (1461818903826) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12213927644518803901668654521052674849651104396373495052306894147441071399726849413088223608789182102131053938362376203952266925514174857509597188519664549888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2999774491977722617401773538811809104891493121037256721365524869720734987031943203111261568287599829187494821668763982693989429305721400 : Int) * 12213927644518803901668654521052674849651104396373495052306894147441071399726849413088223608789182102131053938362376203952266925514174857509597188519664549888 - (226262083801987969973265139289608477820810107954851899682735303768257463830030034872771701492245710209612012100313234798622237087786197662353515625 : Int) * 10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093) * (2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128 : Int) = (803583031829777450575541441816131733279350924983178461212995535502929769861989968103715111217394120575234459176491795500810667557021678612267711280493464905025 : Int) * 10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093 * 12213927644518803901668654521052674849651104396373495052306894147441071399726849413088223608789182102131053938362376203952266925514174857509597188519664549888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogP6) / ((1 : Rat) - (q11EdgeS000G023082E2LogY ^ 2))))) = N3.frac (803583031829777450575541441816131733279350924983178461212995535502929769861989968103715111217394120575234459176491795500810667557021678612267711280493464905025) (2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G023082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1345356600706025934832315060788711495527937467366350821057745241193240877788973910533609225096846134945046167260031177097784833809745021860464549325963264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((803583031829777450575541441816131733279350924983178461212995535502929769861989968103715111217394120575234459176491795500810667557021678612267711280493464905025 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128) * (1345356600706025934832315060788711495527937467366350821057745241193240877788973910533609225096846134945046167260031177097784833809745021860464549325963264000000000000000000000 : Int) = (-2414412154603319588741951789707128459232665539142739528915175808700901925592936653952786473775382912511595472122290719313221200203942720273431071743544076459490733626360457931 : Int) * 2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogP6) / ((1 : Rat) - (q11EdgeS000G023082E2LogY ^ 2))))) + ((q11EdgeS000G023082E2LogK : Rat) * L2.hi)) = N3.frac (-2414412154603319588741951789707128459232665539142739528915175808700901925592936653952786473775382912511595472122290719313221200203942720273431071743544076459490733626360457931) (1345356600706025934832315060788711495527937467366350821057745241193240877788973910533609225096846134945046167260031177097784833809745021860464549325963264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12213927644518803901668654521052674849651104396373495052306894147441071399726849413088223608789182102131053938362376203952266925514174857509597188519664549888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2999774491977722617401773538811809104891493121037256721365524869720734987031943203111261568287599829187494821668763982693989429305721400 : Int) * 12213927644518803901668654521052674849651104396373495052306894147441071399726849413088223608789182102131053938362376203952266925514174857509597188519664549888 + (226262083801987969973265139289608477820810107954851899682735303768257463830030034872771701492245710209612012100313234798622237087786197662353515625 : Int) * 10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093) * (2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128 : Int) = (803583031934310533292059883943780227631150041736392731088137113156353480202924916393188987328614646664651977293332545091155382033985152146824934600500789123775 : Int) * 10532347336400360759549435193238691293593925710212707384202341940896355903136334488123974683427143465969964693203513152473858741989794093 * 12213927644518803901668654521052674849651104396373495052306894147441071399726849413088223608789182102131053938362376203952266925514174857509597188519664549888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogP6) / ((1 : Rat) - (q11EdgeS000G023082E2LogY ^ 2))))) = N3.frac (803583031934310533292059883943780227631150041736392731088137113156353480202924916393188987328614646664651977293332545091155382033985152146824934600500789123775) (2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1461818903826 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((803583031934310533292059883943780227631150041736392731088137113156353480202924916393188987328614646664651977293332545091155382033985152146824934600500789123775 : Int) * 1461818903826 + (1 : Int) * 2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128) * (2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128 : Int) = (803583031936240606352751180362974533502093257498646633817934111616887528872055967637116330281395846522096309427094298148246955899038211764607115617896372378303 : Int) * 2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128 * 1461818903826 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogP6) / ((1 : Rat) - (q11EdgeS000G023082E2LogY ^ 2))))) + ((q11EdgeS000G023082E2LogUp - q11EdgeS000G023082E2LogDown) / q11EdgeS000G023082E2LogDown)) = N3.frac (803583031936240606352751180362974533502093257498646633817934111616887528872055967637116330281395846522096309427094298148246955899038211764607115617896372378303) (2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G023082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1345356600706025934832315060788711495527937467366350821057745241193240877788973910533609225096846134945046167260031177097784833809745021860464549325963264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((803583031936240606352751180362974533502093257498646633817934111616887528872055967637116330281395846522096309427094298148246955899038211764607115617896372378303 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128) * (1345356600706025934832315060788711495527937467366350821057745241193240877788973910533609225096846134945046167260031177097784833809745021860464549325963264000000000000000000000 : Int) = (-2414412154552554000083774418489165082554866929362162023671995156339678422918206983820350731614579865050022830171924982426141432632826435015291306329885824387379531933948974389 : Int) * 2821417285883843701285459194363167890269405115562277357082892548058887493336902214423379653630301065592273459761708903112973659793774392084716950548042511024128 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogP6) / ((1 : Rat) - (q11EdgeS000G023082E2LogY ^ 2))))) + ((q11EdgeS000G023082E2LogUp - q11EdgeS000G023082E2LogDown) / q11EdgeS000G023082E2LogDown)) + ((q11EdgeS000G023082E2LogK : Rat) * L2.lo)) = N3.frac (-2414412154552554000083774418489165082554866929362162023671995156339678422918206983820350731614579865050022830171924982426141432632826435015291306329885824387379531933948974389) (1345356600706025934832315060788711495527937467366350821057745241193240877788973910533609225096846134945046167260031177097784833809745021860464549325963264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1345356600706025934832315060788711495527937467366350821057745241193240877788973910533609225096846134945046167260031177097784833809745021860464549325963264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1973212334066 : Int) * 1345356600706025934832315060788711495527937467366350821057745241193240877788973910533609225096846134945046167260031177097784833809745021860464549325963264000000000000000000000 ≤ (-2414412154603319588741951789707128459232665539142739528915175808700901925592936653952786473775382912511595472122290719313221200203942720273431071743544076459490733626360457931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181725790791715100976830433724068038635626478844617488173103276921253047519442160770944496865220315282452787071653205793442020705813645252373284034491970491993517765420908544 rfl
  have hInt114 : (-2414412154603319588741951789707128459232665539142739528915175808700901925592936653952786473775382912511595472122290719313221200203942720273431071743544076459490733626360457931 : Int) * 1099511627776 < ((-1973212334066 : Int)+1) * 1345356600706025934832315060788711495527937467366350821057745241193240877788973910533609225096846134945046167260031177097784833809745021860464549325963264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1163630809914310833855484627064643456892310988521733332884641964271987830269531749762664728231625819662593380188377971304342813103931376608091265291471293508006482234579091455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogP6) / ((1 : Rat) - (q11EdgeS000G023082E2LogY ^ 2))))) + ((q11EdgeS000G023082E2LogK : Rat) * L2.hi))) = N3.frac (-1973212334066) 1099511627776 := root129_rdn_cert (-1973212334066 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1345356600706025934832315060788711495527937467366350821057745241193240877788973910533609225096846134945046167260031177097784833809745021860464549325963264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1973212334024 : Int)-1) * 1345356600706025934832315060788711495527937467366350821057745241193240877788973910533609225096846134945046167260031177097784833809745021860464549325963264000000000000000000000 < (-2414412154552554000083774418489165082554866929362162023671995156339678422918206983820350731614579865050022830171924982426141432632826435015291306329885824387379531933948974389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839460182404096854043436923946681242142797296082967626123979756838686526249464187840156525709649142251014692661177290058068480065873572659497480451910452198789853824874971135 rfl
  have hInt118 : (-2414412154552554000083774418489165082554866929362162023671995156339678422918206983820350731614579865050022830171924982426141432632826435015291306329885824387379531933948974389 : Int) * 1099511627776 ≤ (-1973212334024 : Int) * 1345356600706025934832315060788711495527937467366350821057745241193240877788973910533609225096846134945046167260031177097784833809745021860464549325963264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505896418301929080788878136842030253385140171283383194933765484354554351539509722693452699387196992694031474598853887039716353743871449200967068874052811801210146175125028864 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogP6) / ((1 : Rat) - (q11EdgeS000G023082E2LogY ^ 2))))) + ((q11EdgeS000G023082E2LogUp - q11EdgeS000G023082E2LogDown) / q11EdgeS000G023082E2LogDown)) + ((q11EdgeS000G023082E2LogK : Rat) * L2.lo))) = N3.frac (-1973212334024) 1099511627776 := root129_rup_cert (-1973212334024 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G023082E2LogPositive.lo = N3.frac (-986606167033) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G023082E2LogPositive.hi = N3.frac (-246651541753) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1973212334066 : Int) * 549755813888 = (-986606167033 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogP6) / ((1 : Rat) - (q11EdgeS000G023082E2LogY ^ 2))))) + ((q11EdgeS000G023082E2LogK : Rat) * L2.hi))) = q11EdgeS000G023082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1973212334024 : Int) * 137438953472 = (-246651541753 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082E2LogY * q11EdgeS000G023082E2LogP6) / ((1 : Rat) - (q11EdgeS000G023082E2LogY ^ 2))))) + ((q11EdgeS000G023082E2LogUp - q11EdgeS000G023082E2LogDown) / q11EdgeS000G023082E2LogDown)) + ((q11EdgeS000G023082E2LogK : Rat) * L2.lo))) = q11EdgeS000G023082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G023082E2LogValue : QI := ⟨((-986606167033 : Rat) / 549755813888), ((-246651541753 : Rat) / 137438953472)⟩
theorem q11EdgeS000G023082E2LogValue_exact : logI q11EdgeS000G023082E2LogArgument = q11EdgeS000G023082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082E2LogArgument q11EdgeS000G023082E2LogK q11EdgeS000G023082E2LogPositive q11EdgeS000G023082E2LogValue q11EdgeS000G023082E2LogK_exact q11EdgeS000G023082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E2LogArgument = N3.frac (259839985821228870088539215056181521515361) (1563515617557413544393917181292284025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt7 : (0 : Int) * 1563515617557413544393917181292284025000000 < (259839985821228870088539215056181521515361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259839985821228870088539215056181521515360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082E2LogPositive.lo = N3.frac (-986606167033) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G023082E2LogPositive.hi = N3.frac (-246651541753) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G023082E2LogValue.lo = N3.frac (-986606167033) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G023082E2LogValue.hi = N3.frac (-246651541753) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-986606167033 : Int) * 549755813888 = (-986606167033 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G023082E2LogPositive.lo = q11EdgeS000G023082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-246651541753 : Int) * 137438953472 = (-246651541753 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G023082E2LogPositive.hi = q11EdgeS000G023082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082E2AtanMagnitude : Rat := ((507126629549823282481 : Rat) / 51600071925000000000)
def q11EdgeS000G023082E2AtanReduced : Rat := ((51600071925000000000 : Rat) / 507126629549823282481)
def q11EdgeS000G023082E2AtanRatio : Rat := ((51600071925000000000 : Rat) / 507126629549823282481)
def q11EdgeS000G023082E2AtanDown : Rat := ((111875172333 : Rat) / 1099511627776)
def q11EdgeS000G023082E2AtanUp : Rat := ((55937586167 : Rat) / 549755813888)
def q11EdgeS000G023082E2AtanIndex : Nat := 0
theorem q11EdgeS000G023082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082E2AtanArgument = q11EdgeS000G023082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082E2AtanArgument = N3.frac (507126629549823282481) (51600071925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (0 : Int) * 51600071925000000000 ≤ (507126629549823282481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507126629549823282481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082E2AtanMagnitude = N3.frac (507126629549823282481) (51600071925000000000) := rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (507126629549823282481 : Int) * 51600071925000000000 = (507126629549823282481 : Int) * 51600071925000000000 := rfl
  have hBridge11 : q11EdgeS000G023082E2AtanArgument = q11EdgeS000G023082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082E2AtanMagnitude = q11EdgeS000G023082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G023082E2AtanMagnitude = N3.frac (507126629549823282481) (51600071925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (1 : Int) * 51600071925000000000 < (507126629549823282481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455526557624823282480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (507126629549823282481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (507126629549823282481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 51600071925000000000 * (507126629549823282481 : Int) = (51600071925000000000 : Int) * 1 * (507126629549823282481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082E2AtanMagnitude) = N3.frac (51600071925000000000) (507126629549823282481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082E2AtanReduced = N3.frac (51600071925000000000) (507126629549823282481) := rfl
  have hInt14 : (507126629549823282481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (507126629549823282481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (51600071925000000000 : Int) * 507126629549823282481 = (51600071925000000000 : Int) * 507126629549823282481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082E2AtanMagnitude) = q11EdgeS000G023082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082E2AtanIndex_exact : atIdx q11EdgeS000G023082E2AtanReduced = q11EdgeS000G023082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G023082E2AtanReduced = N3.frac (51600071925000000000) (507126629549823282481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (507126629549823282481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507126629549823282480 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (51600071925000000000 : Int) * 8 < (1 : Int) * 507126629549823282481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94326054149823282480 rfl
  have hBridge13 : q11EdgeS000G023082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082E2AtanIndex]
theorem q11EdgeS000G023082E2AtanRatio_exact : (q11EdgeS000G023082E2AtanReduced - (q11EdgeS000G023082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082E2AtanReduced * ((q11EdgeS000G023082E2AtanIndex : Rat) / 4)) = q11EdgeS000G023082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G023082E2AtanReduced = N3.frac (51600071925000000000) (507126629549823282481) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (507126629549823282481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507126629549823282481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((51600071925000000000 : Int) * 1 - (0 : Int) * 507126629549823282481) * (507126629549823282481 : Int) = (51600071925000000000 : Int) * 507126629549823282481 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082E2AtanReduced - ((q11EdgeS000G023082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (51600071925000000000) (507126629549823282481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (507126629549823282481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51600071925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 507126629549823282481 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082E2AtanReduced * ((q11EdgeS000G023082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082E2AtanReduced * ((q11EdgeS000G023082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (507126629549823282481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507126629549823282481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (51600071925000000000 : Int) * 1 * (507126629549823282481 : Int) = (51600071925000000000 : Int) * 507126629549823282481 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082E2AtanReduced - ((q11EdgeS000G023082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082E2AtanReduced * ((q11EdgeS000G023082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (51600071925000000000) (507126629549823282481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082E2AtanRatio = N3.frac (51600071925000000000) (507126629549823282481) := rfl
  have hInt35 : (507126629549823282481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (507126629549823282481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (51600071925000000000 : Int) * 507126629549823282481 = (51600071925000000000 : Int) * 507126629549823282481 := rfl
  have hBridge38 : ((q11EdgeS000G023082E2AtanReduced - ((q11EdgeS000G023082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082E2AtanReduced * ((q11EdgeS000G023082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082E2AtanDown_exact : rdn q11EdgeS000G023082E2AtanRatio = q11EdgeS000G023082E2AtanDown := by
  have hBridge1 : q11EdgeS000G023082E2AtanRatio = N3.frac (51600071925000000000) (507126629549823282481) := rfl
  have hInt2 : 0 < (507126629549823282481 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111875172333 : Int) * 507126629549823282481 ≤ (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75497851542385201827 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 < ((111875172333 : Int)+1) * 507126629549823282481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431628778007438080653 rfl
  have hBridge5 : (rdn q11EdgeS000G023082E2AtanRatio) = N3.frac (111875172333) 1099511627776 := root129_rdn_cert (111875172333 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111875172333 : Int) * 1099511627776 = (111875172333 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082E2AtanRatio) = q11EdgeS000G023082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082E2AtanUp_exact : rup q11EdgeS000G023082E2AtanRatio = q11EdgeS000G023082E2AtanUp := by
  have hBridge1 : q11EdgeS000G023082E2AtanRatio = N3.frac (51600071925000000000) (507126629549823282481) := rfl
  have hInt2 : 0 < (507126629549823282481 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111875172334 : Int)-1) * 507126629549823282481 < (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75497851542385201826 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 ≤ (111875172334 : Int) * 507126629549823282481 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431628778007438080654 rfl
  have hBridge5 : (rup q11EdgeS000G023082E2AtanRatio) = N3.frac (111875172334) 1099511627776 := root129_rup_cert (111875172334 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082E2AtanUp = N3.frac (55937586167) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111875172334 : Int) * 549755813888 = (55937586167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082E2AtanRatio) = q11EdgeS000G023082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082E2AtanH0 : Rat := ((990756478786032406401383516882960534923559586605099697590603845370111183044143470341288694759989843542151728042228561975877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G023082E2AtanH1 : Rat := ((817284160124417074448863800874350561212412412936945650501835202276723926055083617623186895282888841 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G023082E2AtanH2 : Rat := ((135049183775440371006497231569516918853317752594909181396613302337566816757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G023082E2AtanH3 : Rat := ((15948160622828541161613923554741927688702121724791 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G023082E2AtanH4 : Rat := ((13185539528100074883801935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G023082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082E2AtanP1 : Rat := ((12516054184538448662889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G023082E2AtanP2 : Rat := ((156651612350302411136332074917718951965826321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G023082E2AtanP3 : Rat := ((1960660068271697417777603552638468493315304294349270664564452101369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G023082E2AtanP4 : Rat := ((24539727651949418906698121854258712476000109832773736690542895728694146245439024336395041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G023082E2AtanP5 : Rat := ((307140560965615403805400117843508736462087367319928229073457883227697080148148503818313038653614184364940333449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G023082E2AtanP6 : Rat := ((3844187903315177179304340667613380074047342260414333401449876533147850557256427213405036911172298105597231973773298052771879851674161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G023082E2AtanH6_exact : hsum (-q11EdgeS000G023082E2AtanDown ^ 2) 6 0 = q11EdgeS000G023082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge8 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (-12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082E2AtanH5_exact : hsum (-q11EdgeS000G023082E2AtanDown ^ 2) 5 1 = q11EdgeS000G023082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge8 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (-12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12516054184538448662889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH6)) = q11EdgeS000G023082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082E2AtanDown ^ 2) 5 0 q11EdgeS000G023082E2AtanH6 q11EdgeS000G023082E2AtanH5 q11EdgeS000G023082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3729ac0a3e100317 : q11EdgeS000G023082E2AtanH4 = N3.frac (13185539528100074883801935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanH4_exact : hsum (-q11EdgeS000G023082E2AtanDown ^ 2) 4 2 = q11EdgeS000G023082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge8 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (-12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E2AtanH4 = N3.frac (13185539528100074883801935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3729ac0a3e100317
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12516054184538448662889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12516054184538448662889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH5) = N3.frac (-12516054184538448662889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12516054184538448662889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13185539528100074883801935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH5)) = N3.frac (13185539528100074883801935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13185539528100074883801935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13185539528100074883801935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH5)) = q11EdgeS000G023082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082E2AtanDown ^ 2) 4 1 q11EdgeS000G023082E2AtanH5 q11EdgeS000G023082E2AtanH4 q11EdgeS000G023082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ee40c33e4fcc100c : q11EdgeS000G023082E2AtanH3 = N3.frac (15948160622828541161613923554741927688702121724791) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanH3_exact : hsum (-q11EdgeS000G023082E2AtanDown ^ 2) 3 3 = q11EdgeS000G023082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge8 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (-12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E2AtanH3 = N3.frac (15948160622828541161613923554741927688702121724791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee40c33e4fcc100c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082E2AtanH4 = N3.frac (13185539528100074883801935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3729ac0a3e100317
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12516054184538448662889 : Int) * (13185539528100074883801935 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-18336769687341562660944229305312218216162321135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH4) = N3.frac (-18336769687341562660944229305312218216162321135) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-18336769687341562660944229305312218216162321135 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15948160622828541161613923554741927688702121724791 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH4)) = N3.frac (15948160622828541161613923554741927688702121724791) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15948160622828541161613923554741927688702121724791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15948160622828541161613923554741927688702121724791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH4)) = q11EdgeS000G023082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082E2AtanDown ^ 2) 3 2 q11EdgeS000G023082E2AtanH4 q11EdgeS000G023082E2AtanH3 q11EdgeS000G023082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f17f7bce4338a111 : q11EdgeS000G023082E2AtanH2 = N3.frac (135049183775440371006497231569516918853317752594909181396613302337566816757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanH2_exact : hsum (-q11EdgeS000G023082E2AtanDown ^ 2) 2 4 = q11EdgeS000G023082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge8 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (-12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E2AtanH2 = N3.frac (135049183775440371006497231569516918853317752594909181396613302337566816757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f17f7bce4338a111
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082E2AtanH3 = N3.frac (15948160622828541161613923554741927688702121724791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee40c33e4fcc100c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12516054184538448662889 : Int) * (15948160622828541161613923554741927688702121724791 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-199608042499044474283335197537561373079701492902695675750075032392981199 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH3) = N3.frac (-199608042499044474283335197537561373079701492902695675750075032392981199) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-199608042499044474283335197537561373079701492902695675750075032392981199 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135049183775440371006497231569516918853317752594909181396613302337566816757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH3)) = N3.frac (135049183775440371006497231569516918853317752594909181396613302337566816757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135049183775440371006497231569516918853317752594909181396613302337566816757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135049183775440371006497231569516918853317752594909181396613302337566816757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH3)) = q11EdgeS000G023082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082E2AtanDown ^ 2) 2 3 q11EdgeS000G023082E2AtanH3 q11EdgeS000G023082E2AtanH2 q11EdgeS000G023082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e501adbe01e98232 : q11EdgeS000G023082E2AtanH1 = N3.frac (817284160124417074448863800874350561212412412936945650501835202276723926055083617623186895282888841) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanH1_exact : hsum (-q11EdgeS000G023082E2AtanDown ^ 2) 1 5 = q11EdgeS000G023082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge8 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (-12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E2AtanH1 = N3.frac (817284160124417074448863800874350561212412412936945650501835202276723926055083617623186895282888841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e501adbe01e98232
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082E2AtanH2 = N3.frac (135049183775440371006497231569516918853317752594909181396613302337566816757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f17f7bce4338a111
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12516054184538448662889 : Int) * (135049183775440371006497231569516918853317752594909181396613302337566816757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1690282901711102424406518666975667636542942723455221975925272244943556123487664711884502729230973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH2) = N3.frac (-1690282901711102424406518666975667636542942723455221975925272244943556123487664711884502729230973) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1690282901711102424406518666975667636542942723455221975925272244943556123487664711884502729230973 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817284160124417074448863800874350561212412412936945650501835202276723926055083617623186895282888841 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH2)) = N3.frac (817284160124417074448863800874350561212412412936945650501835202276723926055083617623186895282888841) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817284160124417074448863800874350561212412412936945650501835202276723926055083617623186895282888841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817284160124417074448863800874350561212412412936945650501835202276723926055083617623186895282888841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH2)) = q11EdgeS000G023082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082E2AtanDown ^ 2) 1 4 q11EdgeS000G023082E2AtanH2 q11EdgeS000G023082E2AtanH1 q11EdgeS000G023082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bb94e4e642d8886e : q11EdgeS000G023082E2AtanH0 = N3.frac (990756478786032406401383516882960534923559586605099697590603845370111183044143470341288694759989843542151728042228561975877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanH0_exact : hsum (-q11EdgeS000G023082E2AtanDown ^ 2) 0 6 = q11EdgeS000G023082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge8 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (-12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E2AtanH0 = N3.frac (990756478786032406401383516882960534923559586605099697590603845370111183044143470341288694759989843542151728042228561975877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb94e4e642d8886e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082E2AtanH1 = N3.frac (817284160124417074448863800874350561212412412936945650501835202276723926055083617623186895282888841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e501adbe01e98232
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12516054184538448662889 : Int) * (817284160124417074448863800874350561212412412936945650501835202276723926055083617623186895282888841 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3409724277427400616145364338199036693377143634151354849200006898038151432340389591124766252863221560670993167279222973883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH1) = N3.frac (-3409724277427400616145364338199036693377143634151354849200006898038151432340389591124766252863221560670993167279222973883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3409724277427400616145364338199036693377143634151354849200006898038151432340389591124766252863221560670993167279222973883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990756478786032406401383516882960534923559586605099697590603845370111183044143470341288694759989843542151728042228561975877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH1)) = N3.frac (990756478786032406401383516882960534923559586605099697590603845370111183044143470341288694759989843542151728042228561975877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990756478786032406401383516882960534923559586605099697590603845370111183044143470341288694759989843542151728042228561975877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990756478786032406401383516882960534923559586605099697590603845370111183044143470341288694759989843542151728042228561975877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082E2AtanDown ^ 2)) * q11EdgeS000G023082E2AtanH1)) = q11EdgeS000G023082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082E2AtanDown ^ 2) 0 5 q11EdgeS000G023082E2AtanH1 q11EdgeS000G023082E2AtanH0 q11EdgeS000G023082E2AtanH1_exact hBridge33
theorem q11EdgeS000G023082E2AtanP0_exact : (q11EdgeS000G023082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G023082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e65ea8baf4640f7d : q11EdgeS000G023082E2AtanP1 = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanP1_exact : (q11EdgeS000G023082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G023082E2AtanP1 = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e65ea8baf4640f7d
  have hBridge2 : q11EdgeS000G023082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge10 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12516054184538448662889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E2AtanP0 * (q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12516054184538448662889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12516054184538448662889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082E2AtanP0 * (q11EdgeS000G023082E2AtanDown ^ 2)) = q11EdgeS000G023082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E2AtanDown ^ 2) 0 q11EdgeS000G023082E2AtanP0 q11EdgeS000G023082E2AtanP1 q11EdgeS000G023082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_db468da6ace08711 : q11EdgeS000G023082E2AtanP2 = N3.frac (156651612350302411136332074917718951965826321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanP2_exact : (q11EdgeS000G023082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G023082E2AtanP2 = N3.frac (156651612350302411136332074917718951965826321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db468da6ace08711
  have hBridge2 : q11EdgeS000G023082E2AtanP1 = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e65ea8baf4640f7d
  have hBridge3 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge10 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12516054184538448662889 : Int) * (12516054184538448662889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (156651612350302411136332074917718951965826321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E2AtanP1 * (q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (156651612350302411136332074917718951965826321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156651612350302411136332074917718951965826321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (156651612350302411136332074917718951965826321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082E2AtanP1 * (q11EdgeS000G023082E2AtanDown ^ 2)) = q11EdgeS000G023082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E2AtanDown ^ 2) 1 q11EdgeS000G023082E2AtanP1 q11EdgeS000G023082E2AtanP2 q11EdgeS000G023082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c49b59327097bc07 : q11EdgeS000G023082E2AtanP3 = N3.frac (1960660068271697417777603552638468493315304294349270664564452101369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanP3_exact : (q11EdgeS000G023082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G023082E2AtanP3 = N3.frac (1960660068271697417777603552638468493315304294349270664564452101369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c49b59327097bc07
  have hBridge2 : q11EdgeS000G023082E2AtanP2 = N3.frac (156651612350302411136332074917718951965826321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db468da6ace08711
  have hBridge3 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge10 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156651612350302411136332074917718951965826321 : Int) * (12516054184538448662889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1960660068271697417777603552638468493315304294349270664564452101369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E2AtanP2 * (q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (1960660068271697417777603552638468493315304294349270664564452101369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1960660068271697417777603552638468493315304294349270664564452101369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1960660068271697417777603552638468493315304294349270664564452101369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082E2AtanP2 * (q11EdgeS000G023082E2AtanDown ^ 2)) = q11EdgeS000G023082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E2AtanDown ^ 2) 2 q11EdgeS000G023082E2AtanP2 q11EdgeS000G023082E2AtanP3 q11EdgeS000G023082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31ed1378591fc831 : q11EdgeS000G023082E2AtanP4 = N3.frac (24539727651949418906698121854258712476000109832773736690542895728694146245439024336395041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanP4_exact : (q11EdgeS000G023082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G023082E2AtanP4 = N3.frac (24539727651949418906698121854258712476000109832773736690542895728694146245439024336395041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31ed1378591fc831
  have hBridge2 : q11EdgeS000G023082E2AtanP3 = N3.frac (1960660068271697417777603552638468493315304294349270664564452101369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c49b59327097bc07
  have hBridge3 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge10 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1960660068271697417777603552638468493315304294349270664564452101369 : Int) * (12516054184538448662889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24539727651949418906698121854258712476000109832773736690542895728694146245439024336395041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E2AtanP3 * (q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (24539727651949418906698121854258712476000109832773736690542895728694146245439024336395041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24539727651949418906698121854258712476000109832773736690542895728694146245439024336395041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24539727651949418906698121854258712476000109832773736690542895728694146245439024336395041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082E2AtanP3 * (q11EdgeS000G023082E2AtanDown ^ 2)) = q11EdgeS000G023082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E2AtanDown ^ 2) 3 q11EdgeS000G023082E2AtanP3 q11EdgeS000G023082E2AtanP4 q11EdgeS000G023082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_51d48de31be51cc4 : q11EdgeS000G023082E2AtanP5 = N3.frac (307140560965615403805400117843508736462087367319928229073457883227697080148148503818313038653614184364940333449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanP5_exact : (q11EdgeS000G023082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G023082E2AtanP5 = N3.frac (307140560965615403805400117843508736462087367319928229073457883227697080148148503818313038653614184364940333449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_51d48de31be51cc4
  have hBridge2 : q11EdgeS000G023082E2AtanP4 = N3.frac (24539727651949418906698121854258712476000109832773736690542895728694146245439024336395041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31ed1378591fc831
  have hBridge3 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge10 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24539727651949418906698121854258712476000109832773736690542895728694146245439024336395041 : Int) * (12516054184538448662889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (307140560965615403805400117843508736462087367319928229073457883227697080148148503818313038653614184364940333449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E2AtanP4 * (q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (307140560965615403805400117843508736462087367319928229073457883227697080148148503818313038653614184364940333449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307140560965615403805400117843508736462087367319928229073457883227697080148148503818313038653614184364940333449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (307140560965615403805400117843508736462087367319928229073457883227697080148148503818313038653614184364940333449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082E2AtanP4 * (q11EdgeS000G023082E2AtanDown ^ 2)) = q11EdgeS000G023082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E2AtanDown ^ 2) 4 q11EdgeS000G023082E2AtanP4 q11EdgeS000G023082E2AtanP5 q11EdgeS000G023082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c1688c43c9eb5d11 : q11EdgeS000G023082E2AtanP6 = N3.frac (3844187903315177179304340667613380074047342260414333401449876533147850557256427213405036911172298105597231973773298052771879851674161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanP6_exact : (q11EdgeS000G023082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G023082E2AtanP6 = N3.frac (3844187903315177179304340667613380074047342260414333401449876533147850557256427213405036911172298105597231973773298052771879851674161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1688c43c9eb5d11
  have hBridge2 : q11EdgeS000G023082E2AtanP5 = N3.frac (307140560965615403805400117843508736462087367319928229073457883227697080148148503818313038653614184364940333449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_51d48de31be51cc4
  have hBridge3 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111875172333 : Int) * (111875172333 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12516054184538448662889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E2AtanDown ^ 2) = (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanDown) := pow_two q11EdgeS000G023082E2AtanDown
  have hBridge10 : (q11EdgeS000G023082E2AtanDown ^ 2) = N3.frac (12516054184538448662889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (307140560965615403805400117843508736462087367319928229073457883227697080148148503818313038653614184364940333449 : Int) * (12516054184538448662889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3844187903315177179304340667613380074047342260414333401449876533147850557256427213405036911172298105597231973773298052771879851674161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E2AtanP5 * (q11EdgeS000G023082E2AtanDown ^ 2)) = N3.frac (3844187903315177179304340667613380074047342260414333401449876533147850557256427213405036911172298105597231973773298052771879851674161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3844187903315177179304340667613380074047342260414333401449876533147850557256427213405036911172298105597231973773298052771879851674161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3844187903315177179304340667613380074047342260414333401449876533147850557256427213405036911172298105597231973773298052771879851674161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082E2AtanP5 * (q11EdgeS000G023082E2AtanDown ^ 2)) = q11EdgeS000G023082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E2AtanDown ^ 2) 5 q11EdgeS000G023082E2AtanP5 q11EdgeS000G023082E2AtanP6 q11EdgeS000G023082E2AtanP5_exact hBridge19
def q11EdgeS000G023082E2AtanSeries : QI := ⟨((1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803 : Rat) / (5005 * 2 ^ 520)), ((1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G023082E2AtanShifted : QI := ⟨((1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803 : Rat) / (5005 * 2 ^ 520)), ((1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G023082E2AtanPositive : QI := ⟨((481471508922054929471669591893552775710719193267587697822608308723419729306753216706755599070922141475801431167876488415659571364991641028508284861823875410306191829958062423 : Rat) / (95462799072265625 * 2 ^ 520)), ((481471508922359256575323184246800226667022291092215196179743777111677928850421257471168659498152163986169499433875677325644358021274865028337691371565502937516328863973576361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G023082E2AtanValue : QI := ⟨((1615617355775 : Rat) / 1099511627776), ((1615617355777 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d09052eb2f07a8d1 : q11EdgeS000G023082E2AtanSeries.lo = N3.frac (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9707bbb34bcb7eaf : q11EdgeS000G023082E2AtanSeries.hi = N3.frac (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanSeries_exact : atser q11EdgeS000G023082E2AtanRatio = q11EdgeS000G023082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082E2AtanRatio q11EdgeS000G023082E2AtanDown q11EdgeS000G023082E2AtanUp q11EdgeS000G023082E2AtanH0 q11EdgeS000G023082E2AtanP6 q11EdgeS000G023082E2AtanSeries
    q11EdgeS000G023082E2AtanDown_exact q11EdgeS000G023082E2AtanUp_exact q11EdgeS000G023082E2AtanH0_exact q11EdgeS000G023082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E2AtanDown = N3.frac (111875172333) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082E2AtanUp = N3.frac (55937586167) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G023082E2AtanH0 = N3.frac (990756478786032406401383516882960534923559586605099697590603845370111183044143470341288694759989843542151728042228561975877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb94e4e642d8886e
  have hBridge7 : q11EdgeS000G023082E2AtanP6 = N3.frac (3844187903315177179304340667613380074047342260414333401449876533147850557256427213405036911172298105597231973773298052771879851674161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1688c43c9eb5d11
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (111875172333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111875172333 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (111875172333 : Int) * (990756478786032406401383516882960534923559586605099697590603845370111183044143470341288694759989843542151728042228561975877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (110841051804223634099477473320906824835811093733239767084594990082313672770434058290808347051578497819607931724358069072426010363811041 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanH0) = N3.frac (110841051804223634099477473320906824835811093733239767084594990082313672770434058290808347051578497819607931724358069072426010363811041) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (111875172333 : Int) * (3844187903315177179304340667613380074047342260414333401449876533147850557256427213405036911172298105597231973773298052771879851674161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (430069184163819388949101953244187167600674716184487313270523009207488368061592878171559472167626863619339758953665455927627386742417240438187613 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanP6) = N3.frac (430069184163819388949101953244187167600674716184487313270523009207488368061592878171559472167626863619339758953665455927627386742417240438187613) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (430069184163819388949101953244187167600674716184487313270523009207488368061592878171559472167626863619339758953665455927627386742417240438187613 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (430069184163819388949101953244187167600674716184487313270523009207488368061592878171559472167626863619339758953665455927627386742417240438187613 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanP6) / (13 : Rat)) = N3.frac (430069184163819388949101953244187167600674716184487313270523009207488368061592878171559472167626863619339758953665455927627386742417240438187613) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((110841051804223634099477473320906824835811093733239767084594990082313672770434058290808347051578497819607931724358069072426010363811041 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (430069184163819388949101953244187167600674716184487313270523009207488368061592878171559472167626863619339758953665455927627386742417240438187613 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanH0) - ((q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanP6) / (13 : Rat))) = N3.frac (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((110841051804223634099477473320906824835811093733239767084594990082313672770434058290808347051578497819607931724358069072426010363811041 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (430069184163819388949101953244187167600674716184487313270523009207488368061592878171559472167626863619339758953665455927627386742417240438187613 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1741981922191957749825103928227222063541882920764786177320372257406039621168480544245083109629909629694884303267232015167583168926983468919158046553170578190813 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanH0) + ((q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanP6) / (13 : Rat))) = N3.frac (1741981922191957749825103928227222063541882920764786177320372257406039621168480544245083109629909629694884303267232015167583168926983468919158046553170578190813) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55937586167 : Int) * 1099511627776 - (111875172333 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G023082E2AtanUp - q11EdgeS000G023082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1741981922191957749825103928227222063541882920764786177320372257406039621168480544245083109629909629694884303267232015167583168926983468919158046553170578190813 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanH0) + ((q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G023082E2AtanUp - q11EdgeS000G023082E2AtanDown)) = N3.frac (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082E2AtanSeries.lo = N3.frac (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d09052eb2f07a8d1
  have hBridge52 : q11EdgeS000G023082E2AtanSeries.hi = N3.frac (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9707bbb34bcb7eaf
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanH0) - ((q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanP6) / (13 : Rat))) = q11EdgeS000G023082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanH0) + ((q11EdgeS000G023082E2AtanDown * q11EdgeS000G023082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G023082E2AtanUp - q11EdgeS000G023082E2AtanDown)) = q11EdgeS000G023082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_64b9cdc6b46af5d6 : q11EdgeS000G023082E2AtanShifted.lo = N3.frac (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d11633dba32ff04 : q11EdgeS000G023082E2AtanShifted.hi = N3.frac (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanShifted_exact : atanS q11EdgeS000G023082E2AtanReduced = q11EdgeS000G023082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082E2AtanReduced q11EdgeS000G023082E2AtanRatio q11EdgeS000G023082E2AtanIndex q11EdgeS000G023082E2AtanSeries q11EdgeS000G023082E2AtanShifted
    q11EdgeS000G023082E2AtanIndex_exact q11EdgeS000G023082E2AtanRatio_exact q11EdgeS000G023082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E2AtanSeries.lo = N3.frac (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d09052eb2f07a8d1
  have hBridge5 : q11EdgeS000G023082E2AtanSeries.hi = N3.frac (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9707bbb34bcb7eaf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082E2AtanSeries.lo) = N3.frac (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082E2AtanSeries.hi) = N3.frac (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082E2AtanShifted.lo = N3.frac (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64b9cdc6b46af5d6
  have hBridge17 : q11EdgeS000G023082E2AtanShifted.hi = N3.frac (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d11633dba32ff04
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082E2AtanSeries.lo) = q11EdgeS000G023082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082E2AtanSeries.hi) = q11EdgeS000G023082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_19c6cdd8c2251891 : q11EdgeS000G023082E2AtanPositive.lo = N3.frac (481471508922054929471669591893552775710719193267587697822608308723419729306753216706755599070922141475801431167876488415659571364991641028508284861823875410306191829958062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5451a80900556b6 : q11EdgeS000G023082E2AtanPositive.hi = N3.frac (481471508922359256575323184246800226667022291092215196179743777111677928850421257471168659498152163986169499433875677325644358021274865028337691371565502937516328863973576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E2AtanPositive_exact : atanP q11EdgeS000G023082E2AtanMagnitude = q11EdgeS000G023082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082E2AtanMagnitude q11EdgeS000G023082E2AtanReduced q11EdgeS000G023082E2AtanShifted q11EdgeS000G023082E2AtanPositive
    q11EdgeS000G023082E2AtanReduced_exact q11EdgeS000G023082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E2AtanMagnitude = N3.frac (507126629549823282481) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (1 : Int) * 51600071925000000000 < (507126629549823282481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455526557624823282480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082E2AtanShifted.lo = N3.frac (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64b9cdc6b46af5d6
  have hBridge24 : q11EdgeS000G023082E2AtanShifted.hi = N3.frac (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d11633dba32ff04
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1741981922207582101319435469345286957676997718125057911024410438016089701751405529797876036558611761740717080582886948957845809074575186037432884421128560521693 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (481471508922054929471669591893552775710719193267587697822608308723419729306753216706755599070922141475801431167876488415659571364991641028508284861823875410306191829958062423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082E2AtanShifted.hi) = N3.frac (481471508922054929471669591893552775710719193267587697822608308723419729306753216706755599070922141475801431167876488415659571364991641028508284861823875410306191829958062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1741981922191626596553297787297731255037884896645733657788910202174821318451390778201675683113717528901315230582245123553188846525919195831366385278033173728803 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (481471508922359256575323184246800226667022291092215196179743777111677928850421257471168659498152163986169499433875677325644358021274865028337691371565502937516328863973576361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082E2AtanShifted.lo) = N3.frac (481471508922359256575323184246800226667022291092215196179743777111677928850421257471168659498152163986169499433875677325644358021274865028337691371565502937516328863973576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082E2AtanPositive.lo = N3.frac (481471508922054929471669591893552775710719193267587697822608308723419729306753216706755599070922141475801431167876488415659571364991641028508284861823875410306191829958062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19c6cdd8c2251891
  have hBridge46 : q11EdgeS000G023082E2AtanPositive.hi = N3.frac (481471508922359256575323184246800226667022291092215196179743777111677928850421257471168659498152163986169499433875677325644358021274865028337691371565502937516328863973576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5451a80900556b6
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (481471508922054929471669591893552775710719193267587697822608308723419729306753216706755599070922141475801431167876488415659571364991641028508284861823875410306191829958062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (481471508922054929471669591893552775710719193267587697822608308723419729306753216706755599070922141475801431167876488415659571364991641028508284861823875410306191829958062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082E2AtanShifted.hi) = q11EdgeS000G023082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (481471508922359256575323184246800226667022291092215196179743777111677928850421257471168659498152163986169499433875677325644358021274865028337691371565502937516328863973576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (481471508922359256575323184246800226667022291092215196179743777111677928850421257471168659498152163986169499433875677325644358021274865028337691371565502937516328863973576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082E2AtanShifted.lo) = q11EdgeS000G023082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082E2AtanValue_exact : atanI q11EdgeS000G023082E2AtanArgument = q11EdgeS000G023082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082E2AtanArgument q11EdgeS000G023082E2AtanMagnitude q11EdgeS000G023082E2AtanPositive q11EdgeS000G023082E2AtanValue
    q11EdgeS000G023082E2AtanMagnitude_exact q11EdgeS000G023082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E2AtanArgument = N3.frac (507126629549823282481) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (0 : Int) * 51600071925000000000 ≤ (507126629549823282481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507126629549823282481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082E2AtanPositive.lo = N3.frac (481471508922054929471669591893552775710719193267587697822608308723419729306753216706755599070922141475801431167876488415659571364991641028508284861823875410306191829958062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19c6cdd8c2251891
  have hBridge10 : q11EdgeS000G023082E2AtanPositive.hi = N3.frac (481471508922359256575323184246800226667022291092215196179743777111677928850421257471168659498152163986169499433875677325644358021274865028337691371565502937516328863973576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5451a80900556b6
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1615617355775 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (481471508922054929471669591893552775710719193267587697822608308723419729306753216706755599070922141475801431167876488415659571364991641028508284861823875410306191829958062423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32277768397481092877653742033011948274898063872049328947043340533477459154539361365025912807414706628989400109742350912764262918990659963057503571516225528901416527748661248 rfl
  have hInt13 : (481471508922054929471669591893552775710719193267587697822608308723419729306753216706755599070922141475801431167876488415659571364991641028508284861823875410306191829958062423 : Int) * 1099511627776 < ((1615617355775 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 295388631452922708310666546619430726861987804936861456480234125412945533865568561578789423434408299501814356971426412195258384461252467881580682040180312071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G023082E2AtanPositive.lo) = N3.frac (1615617355775) 1099511627776 := root129_rdn_cert (1615617355775 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1615617355777 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (481471508922359256575323184246800226667022291092215196179743777111677928850421257471168659498152163986169499433875677325644358021274865028337691371565502937516328863973576361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39222557661594096838384654068116209525557494567923175637730020224522360802958841998742621717508276539643596541673503650793453672407829956447001590127190207319828135344603135 rfl
  have hInt17 : (481471508922359256575323184246800226667022291092215196179743777111677928850421257471168659498152163986169499433875677325644358021274865028337691371565502937516328863973576361 : Int) * 1099511627776 ≤ (1615617355777 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 288443842188809704349935634584326465611328374240987609789547445721900632217149080945072714524314729591160160539495259457229193707835297888191184021569347392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G023082E2AtanPositive.hi) = N3.frac (1615617355777) 1099511627776 := root129_rup_cert (1615617355777 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082E2AtanValue.lo = N3.frac (1615617355775) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G023082E2AtanValue.hi = N3.frac (1615617355777) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1615617355775 : Int) * 1099511627776 = (1615617355775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082E2AtanPositive.lo) = q11EdgeS000G023082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1615617355777 : Int) * 1099511627776 = (1615617355777 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082E2AtanPositive.hi) = q11EdgeS000G023082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082E2 : EV := ⟨⟨((-194848667807 : Rat) / 274877906944), ((-389697335609 : Rat) / 549755813888)⟩, ⟨((-986606167033 : Rat) / 1099511627776), ((-246651541753 : Rat) / 274877906944)⟩, ⟨((1615617355775 : Rat) / 1099511627776), ((1615617355777 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G023082E2AtU_exact : edge q11EdgeS000G023082E2U q11EdgeS000G023082Y = q11EdgeS000G023082E2 := by
  refine q11Edge082_exact q11EdgeS000G023082E2U q11EdgeS000G023082Y q11EdgeS000G023082E2LogArgument q11EdgeS000G023082E2AtanArgument q11EdgeS000G023082E2LogValue q11EdgeS000G023082E2AtanValue q11EdgeS000G023082E2
    q11EdgeS000G023082E2LogArgument_exact q11EdgeS000G023082E2AtanArgument_exact q11EdgeS000G023082E2LogValue_exact q11EdgeS000G023082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E2U = N3.frac (507126629549823282481) (1250406181029753845000) := rfl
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
  have hInt18 : (0 : Int) * 1250406181029753845000 ≤ (507126629549823282481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507126629549823282481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082E2LogValue.lo = N3.frac (-986606167033) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G023082E2LogValue.hi = N3.frac (-246651541753) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-986606167033 : Int) * (1099511627776 : Int) = (-986606167033 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.lo) = N3.frac (-986606167033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-246651541753 : Int) * (274877906944 : Int) = (-246651541753 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.hi) = N3.frac (-246651541753) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082E2AtanValue.lo = N3.frac (1615617355775) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G023082E2AtanValue.hi = N3.frac (1615617355777) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-986606167033 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2086117794809 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2086117794809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374836135485196382004544798720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (507126629549823282481 : Int) * (-2086117794809 : Int) * (1374836135485196382004544798720000 : Int) = (-1057925886125398002444909602441129 : Int) * 1250406181029753845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1057925886125398002444909602441129) (1374836135485196382004544798720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (1615617355775 : Int) * (4296362923391238693764202496 : Int) = (260518661753963481615234375 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082E2AtanValue.lo) = N3.frac (260518661753963481615234375) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374836135485196382004544798720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374836135485196382004544798720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1057925886125398002444909602441129 : Int) * 4296362923391238693764202496 + (260518661753963481615234375 : Int) * 1374836135485196382004544798720000) * (1374836135485196382004544798720000 : Int) = (-974559914364129688328034602441129 : Int) * 1374836135485196382004544798720000 * 4296362923391238693764202496 := rfl
  have hBridge57 : ((q11EdgeS000G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082E2AtanValue.lo)) = N3.frac (-974559914364129688328034602441129) (1374836135485196382004544798720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-246651541753 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-521529448697 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.hi) - (1 : Rat)) = N3.frac (-521529448697) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343709033871299095501136199680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (507126629549823282481 : Int) * (-521529448697 : Int) * (343709033871299095501136199680000 : Int) = (-264481471528687085806090828377257 : Int) * 1250406181029753845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.hi) - (1 : Rat))) = N3.frac (-264481471528687085806090828377257) (343709033871299095501136199680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (1615617355777 : Int) * (4296362923391238693764202496 : Int) = (260518661754285982064765625 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082E2AtanValue.hi) = N3.frac (260518661754285982064765625) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343709033871299095501136199680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343709033871299095501136199680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-264481471528687085806090828377257 : Int) * 4296362923391238693764202496 + (260518661754285982064765625 : Int) * 343709033871299095501136199680000) * (343709033871299095501136199680000 : Int) = (-243639978588344207240909578377257 : Int) * 343709033871299095501136199680000 * 4296362923391238693764202496 := rfl
  have hBridge77 : ((q11EdgeS000G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082E2AtanValue.hi)) = N3.frac (-243639978588344207240909578377257) (343709033871299095501136199680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374836135485196382004544798720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-779394671228 : Int) * 1374836135485196382004544798720000 ≤ (-974559914364129688328034602441129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1115300814322415415273065226960896 rfl
  have hInt80 : (-974559914364129688328034602441129 : Int) * 1099511627776 < ((-779394671228 : Int)+1) * 1374836135485196382004544798720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259535321162780966731479571759103 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082E2AtanValue.lo))) = N3.frac (-779394671228) 1099511627776 := root129_rdn_cert (-779394671228 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343709033871299095501136199680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-779394671218 : Int)-1) * 343709033871299095501136199680000 < (-243639978588344207240909578377257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141167374487354090125036322029567 rfl
  have hInt84 : (-243639978588344207240909578377257 : Int) * 1099511627776 ≤ (-779394671218 : Int) * 343709033871299095501136199680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202541659383945005376099877650432 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082E2AtanValue.hi))) = N3.frac (-779394671218) 1099511627776 := root129_rup_cert (-779394671218 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082E2.g.lo = N3.frac (-194848667807) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-779394671228 : Int) * 274877906944 = (-194848667807 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082E2AtanValue.lo))) = q11EdgeS000G023082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082E2.g.hi = N3.frac (-389697335609) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-779394671218 : Int) * 549755813888 = (-389697335609 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082E2AtanValue.hi))) = q11EdgeS000G023082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082E2.l.lo = N3.frac (-986606167033) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-986606167033 : Int) * 1099511627776 = (-986606167033 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.lo) = q11EdgeS000G023082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082E2.l.hi = N3.frac (-246651541753) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-246651541753 : Int) * 274877906944 = (-246651541753 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E2LogValue.hi) = q11EdgeS000G023082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082E2.a.lo = N3.frac (1615617355775) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1615617355775 : Int) * 1099511627776 = (1615617355775 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G023082E2AtanValue.lo = q11EdgeS000G023082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082E2.a.hi = N3.frac (1615617355777) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1615617355777 : Int) * 1099511627776 = (1615617355777 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G023082E2AtanValue.hi = q11EdgeS000G023082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082E2_exact : edge (q11EdgeS000G023082X - 2) q11EdgeS000G023082Y = q11EdgeS000G023082E2 := by
  rw [q11EdgeS000G023082E2U_exact]
  exact q11EdgeS000G023082E2AtU_exact

end Li2Lean.P0.Q11Data
end
