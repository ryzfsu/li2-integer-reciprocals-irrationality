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
def q11EdgeS000G023082E0U : Rat := ((3007938991609330972481 : Rat) / 1250406181029753845000)
def q11EdgeS000G023082E0LogArgument : Rat := ((9050359544666424035676005047366641179295361 : Rat) / 1563515617557413544393917181292284025000000)
def q11EdgeS000G023082E0AtanArgument : Rat := ((3007938991609330972481 : Rat) / 51600071925000000000)
theorem q11EdgeS000G023082E0U_exact : q11EdgeS000G023082X = q11EdgeS000G023082E0U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082E0U = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007938991609330972481 : Int) * 1250406181029753845000 = (3007938991609330972481 : Int) * 1250406181029753845000 := rfl
  have hBridge6 : q11EdgeS000G023082X = q11EdgeS000G023082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G023082E0LogArgument_exact : q11EdgeS000G023082E0U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082E0LogArgument := by
  have hBridge1 : q11EdgeS000G023082E0U = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hInt2 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007938991609330972481 : Int) * (3007938991609330972481 : Int) * (1563515617557413544393917181292284025000000 : Int) = (9047696977243758862470380047366641179295361 : Int) * 1250406181029753845000 * 1250406181029753845000 := rfl
  have hBridge6 : (q11EdgeS000G023082E0U * q11EdgeS000G023082E0U) = N3.frac (9047696977243758862470380047366641179295361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0U ^ 2) = (q11EdgeS000G023082E0U * q11EdgeS000G023082E0U) := pow_two q11EdgeS000G023082E0U
  have hBridge8 : (q11EdgeS000G023082E0U ^ 2) = N3.frac (9047696977243758862470380047366641179295361) (1563515617557413544393917181292284025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9047696977243758862470380047366641179295361 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 1563515617557413544393917181292284025000000) * (1563515617557413544393917181292284025000000 : Int) = (9050359544666424035676005047366641179295361 : Int) * 1563515617557413544393917181292284025000000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082E0U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (9050359544666424035676005047366641179295361) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082E0LogArgument = N3.frac (9050359544666424035676005047366641179295361) (1563515617557413544393917181292284025000000) := rfl
  have hInt23 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9050359544666424035676005047366641179295361 : Int) * 1563515617557413544393917181292284025000000 = (9050359544666424035676005047366641179295361 : Int) * 1563515617557413544393917181292284025000000 := rfl
  have hBridge26 : ((q11EdgeS000G023082E0U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082E0AtanArgument_exact : q11EdgeS000G023082E0U / q11EdgeS000G023082Y = q11EdgeS000G023082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G023082E0U = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007938991609330972481 : Int) * 250081236205950769 * (51600071925000000000 : Int) = (3007938991609330972481 : Int) * 1250406181029753845000 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082E0U / q11EdgeS000G023082Y) = N3.frac (3007938991609330972481) (51600071925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082E0AtanArgument = N3.frac (3007938991609330972481) (51600071925000000000) := rfl
  have hInt10 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007938991609330972481 : Int) * 51600071925000000000 = (3007938991609330972481 : Int) * 51600071925000000000 := rfl
  have hBridge13 : (q11EdgeS000G023082E0U / q11EdgeS000G023082Y) = q11EdgeS000G023082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082E0LogK : Int := 3
def q11EdgeS000G023082E0LogDown : Rat := ((795560933575 : Rat) / 1099511627776)
def q11EdgeS000G023082E0LogUp : Rat := ((99445116697 : Rat) / 137438953472)
def q11EdgeS000G023082E0LogY : Rat := ((-303950694201 : Rat) / 1895072561351)
theorem q11EdgeS000G023082E0LogK_exact : logRed q11EdgeS000G023082E0LogArgument = q11EdgeS000G023082E0LogK := by
  have hBridge1 : q11EdgeS000G023082E0LogArgument = N3.frac (9050359544666424035676005047366641179295361) (1563515617557413544393917181292284025000000) := rfl
  have hInt2 : (1563515617557413544393917181292284025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (567733938804073839798163765807644455138241 : Int) * 9050359544666424035676005047366641179295361 + (-3286309528467396000783003092284173364789769 : Int) * 1563515617557413544393917181292284025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082E0LogArgument.num = (9050359544666424035676005047366641179295361 : Int) ∧ q11EdgeS000G023082E0LogArgument.den = (1563515617557413544393917181292284025000000 : Nat) := N3.canonical hInt2 (567733938804073839798163765807644455138241) (-3286309528467396000783003092284173364789769) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9050359544666424035676005047366641179295361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9050359544666424035676005047366641179295361 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9050359544666424035676005047366641179295361 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563515617557413544393917181292284025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563515617557413544393917181292284025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563515617557413544393917181292284025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6254062470229654177575668725169136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9050359544666424035676005047366641179295361 : Int) * 1 * (6254062470229654177575668725169136100000000 : Int) = (9050359544666424035676005047366641179295361 : Int) * 1563515617557413544393917181292284025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082E0LogArgument / pow2z (2 : Int)) = N3.frac (9050359544666424035676005047366641179295361) (6254062470229654177575668725169136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6254062470229654177575668725169136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6254062470229654177575668725169136099999999 rfl
  have hInt41 : (4 : Int) * 6254062470229654177575668725169136100000000 < (9050359544666424035676005047366641179295361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2134828753080655396725340241423379137886082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G023082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G023082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9050359544666424035676005047366641179295361 : Int) - (Nat.log2 1563515617557413544393917181292284025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G023082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G023082E0LogDown_exact : rdn (q11EdgeS000G023082E0LogArgument / pow2z q11EdgeS000G023082E0LogK) = q11EdgeS000G023082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G023082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G023082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E0LogArgument = N3.frac (9050359544666424035676005047366641179295361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12508124940459308355151337450338272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9050359544666424035676005047366641179295361 : Int) * 1 * (12508124940459308355151337450338272200000000 : Int) = (9050359544666424035676005047366641179295361 : Int) * 1563515617557413544393917181292284025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E0LogArgument / pow2z q11EdgeS000G023082E0LogK) = N3.frac (9050359544666424035676005047366641179295361) (12508124940459308355151337450338272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12508124940459308355151337450338272200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795560933575 : Int) * 12508124940459308355151337450338272200000000 ≤ (9050359544666424035676005047366641179295361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9689426076179723773911594344285526795547136 rfl
  have hInt18 : (9050359544666424035676005047366641179295361 : Int) * 1099511627776 < ((795560933575 : Int)+1) * 12508124940459308355151337450338272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2818698864279584581239743106052745404452863 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082E0LogArgument / pow2z q11EdgeS000G023082E0LogK)) = N3.frac (795560933575) 1099511627776 := root129_rdn_cert (795560933575 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082E0LogDown = N3.frac (795560933575) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795560933575 : Int) * 1099511627776 = (795560933575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082E0LogArgument / pow2z q11EdgeS000G023082E0LogK)) = q11EdgeS000G023082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082E0LogUp_exact : rup (q11EdgeS000G023082E0LogArgument / pow2z q11EdgeS000G023082E0LogK) = q11EdgeS000G023082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G023082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G023082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E0LogArgument = N3.frac (9050359544666424035676005047366641179295361) (1563515617557413544393917181292284025000000) := rfl
  have hInt10 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12508124940459308355151337450338272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9050359544666424035676005047366641179295361 : Int) * 1 * (12508124940459308355151337450338272200000000 : Int) = (9050359544666424035676005047366641179295361 : Int) * 1563515617557413544393917181292284025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E0LogArgument / pow2z q11EdgeS000G023082E0LogK) = N3.frac (9050359544666424035676005047366641179295361) (12508124940459308355151337450338272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12508124940459308355151337450338272200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795560933576 : Int)-1) * 12508124940459308355151337450338272200000000 < (9050359544666424035676005047366641179295361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9689426076179723773911594344285526795547135 rfl
  have hInt18 : (9050359544666424035676005047366641179295361 : Int) * 1099511627776 ≤ (795560933576 : Int) * 12508124940459308355151337450338272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2818698864279584581239743106052745404452864 rfl
  have hBridge19 : (rup (q11EdgeS000G023082E0LogArgument / pow2z q11EdgeS000G023082E0LogK)) = N3.frac (795560933576) 1099511627776 := root129_rup_cert (795560933576 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082E0LogUp = N3.frac (99445116697) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795560933576 : Int) * 137438953472 = (99445116697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082E0LogArgument / pow2z q11EdgeS000G023082E0LogK)) = q11EdgeS000G023082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082E0LogY_exact : logCoordinate q11EdgeS000G023082E0LogDown = q11EdgeS000G023082E0LogY := by
  have hBridge1 : q11EdgeS000G023082E0LogDown = N3.frac (795560933575) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795560933575 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303950694201 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082E0LogDown - (1 : Rat)) = N3.frac (-303950694201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795560933575 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895072561351 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082E0LogDown + (1 : Rat)) = N3.frac (1895072561351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303950694201 : Int) * 1099511627776 * (1895072561351 : Int) = (-303950694201 : Int) * 1099511627776 * (1895072561351 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082E0LogDown - (1 : Rat)) / (q11EdgeS000G023082E0LogDown + (1 : Rat))) = N3.frac (-303950694201) (1895072561351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082E0LogDown = ((q11EdgeS000G023082E0LogDown - (1 : Rat)) / (q11EdgeS000G023082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082E0LogDown = N3.frac (-303950694201) (1895072561351) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt23 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303950694201 : Int) * 1895072561351 = (-303950694201 : Int) * 1895072561351 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082E0LogDown = q11EdgeS000G023082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082E0LogH0 : Rat := ((3012969176760827317230263854694657066901640424021661142005547084274807355243836359036785740510688582252070112552656530303356 : Rat) / 2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005)
def q11EdgeS000G023082E0LogH1 : Rat := ((844797520834368485566350982978886561379905599141165950663628441903756641172410369495979611785194853 : Rat) / 2495157746197476678114454177341536131473816856113485804944714269649089426610482481649209702290312015)
def q11EdgeS000G023082E0LogH2 : Rat := ((47187050826178651582489211838880187194656482819910642557832182988008629216 : Rat) / 231592806440975795350229685661861533506084539765682536304193824810969778005)
def q11EdgeS000G023082E0LogH3 : Rat := ((13160922982539787581178669559396520121917338770661 : Rat) / 90282050472828893404650875825901443656791446512807)
def q11EdgeS000G023082E0LogH4 : Rat := ((3666888578289751325786620 : Rat) / 32321700115068956930506809)
def q11EdgeS000G023082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082E0LogP1 : Rat := ((92386024505269815028401 : Rat) / 3591300012785439658945201)
def q11EdgeS000G023082E0LogP2 : Rat := ((8535177523888314770676416914082561032436616801 : Rat) / 12897435781832699057807267975128777665255920930401)
def q11EdgeS000G023082E0LogP3 : Rat := ((788531119878773990452880410955830048367501482618306410149394168765201 : Rat) / 46318561288195159070045937132372306701216907953136507260838764962193955601)
def q11EdgeS000G023082E0LogP4 : Rat := ((72849255364288264057841609434310889352029631054855494185878578338342944319548831494915473601 : Rat) / 166343849746498445207630278489435742098254457074232386996314284643272628440698832109947313486020801)
def q11EdgeS000G023082E0LogP5 : Rat := ((6730253091275794089036772806174802532821231208274370128480522750073427153987186401942233756594973574301748180742001 : Rat) / 597390669721379119844665460256326864306574649614866592339025112131086671650383220487169267889927677575182888372626405126001)
def q11EdgeS000G023082E0LogP6 : Rat := ((621781327017273437852053940744840206888189772005470444686357909925909989862378999758226444730651558797865799406373744137865358081068570401 : Rat) / 2145409119808291193637701735144984508544563513177674996859949306657683731542152561101020183018123176702154493813021317103112554288642523099159271201)
theorem q11EdgeS000G023082E0LogH6_exact : hsum (q11EdgeS000G023082E0LogY ^ 2) 6 0 = q11EdgeS000G023082E0LogH6 := by
  have hBridge1 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt2 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge6 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge8 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082E0LogH5_exact : hsum (q11EdgeS000G023082E0LogY ^ 2) 5 1 = q11EdgeS000G023082E0LogH5 := by
  have hBridge1 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt2 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge6 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge8 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92386024505269815028401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3591300012785439658945201 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH6)) = q11EdgeS000G023082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082E0LogY ^ 2) 5 0 q11EdgeS000G023082E0LogH6 q11EdgeS000G023082E0LogH5 q11EdgeS000G023082E0LogH6_exact hBridge32
theorem q11EdgeS000G023082E0LogH4_exact : hsum (q11EdgeS000G023082E0LogY ^ 2) 4 2 = q11EdgeS000G023082E0LogH4 := by
  have hBridge1 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt2 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge6 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge8 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E0LogH4 = N3.frac (3666888578289751325786620) (32321700115068956930506809) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92386024505269815028401 : Int) * (1 : Int) * (3591300012785439658945201 : Int) = (8398729500479074093491 : Int) * 3591300012785439658945201 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH5) = N3.frac (8398729500479074093491) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32321700115068956930506809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3591300012785439658945201 + (8398729500479074093491 : Int) * 9) * (32321700115068956930506809 : Int) = (3666888578289751325786620 : Int) * 9 * 3591300012785439658945201 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH5)) = N3.frac (3666888578289751325786620) (32321700115068956930506809) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32321700115068956930506809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32321700115068956930506809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3666888578289751325786620 : Int) * 32321700115068956930506809 = (3666888578289751325786620 : Int) * 32321700115068956930506809 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH5)) = q11EdgeS000G023082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082E0LogY ^ 2) 4 1 q11EdgeS000G023082E0LogH5 q11EdgeS000G023082E0LogH4 q11EdgeS000G023082E0LogH5_exact hBridge32
theorem q11EdgeS000G023082E0LogH3_exact : hsum (q11EdgeS000G023082E0LogY ^ 2) 3 3 = q11EdgeS000G023082E0LogH3 := by
  have hBridge1 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt2 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge6 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge8 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E0LogH3 = N3.frac (13160922982539787581178669559396520121917338770661) (90282050472828893404650875825901443656791446512807) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082E0LogH4 = N3.frac (3666888578289751325786620) (32321700115068956930506809) := rfl
  have hInt19 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32321700115068956930506809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12897435781832699057807267975128777665255920930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92386024505269815028401 : Int) * (3666888578289751325786620 : Int) * (12897435781832699057807267975128777665255920930401 : Int) = (37641028672441217624485940609677493808773977180 : Int) * 3591300012785439658945201 * 32321700115068956930506809 := rfl
  have hBridge23 : ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH4) = N3.frac (37641028672441217624485940609677493808773977180) (12897435781832699057807267975128777665255920930401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12897435781832699057807267975128777665255920930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90282050472828893404650875825901443656791446512807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12897435781832699057807267975128777665255920930401 + (37641028672441217624485940609677493808773977180 : Int) * 7) * (90282050472828893404650875825901443656791446512807 : Int) = (13160922982539787581178669559396520121917338770661 : Int) * 7 * 12897435781832699057807267975128777665255920930401 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH4)) = N3.frac (13160922982539787581178669559396520121917338770661) (90282050472828893404650875825901443656791446512807) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90282050472828893404650875825901443656791446512807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90282050472828893404650875825901443656791446512807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13160922982539787581178669559396520121917338770661 : Int) * 90282050472828893404650875825901443656791446512807 = (13160922982539787581178669559396520121917338770661 : Int) * 90282050472828893404650875825901443656791446512807 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH4)) = q11EdgeS000G023082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082E0LogY ^ 2) 3 2 q11EdgeS000G023082E0LogH4 q11EdgeS000G023082E0LogH3 q11EdgeS000G023082E0LogH4_exact hBridge32
theorem q11EdgeS000G023082E0LogH2_exact : hsum (q11EdgeS000G023082E0LogY ^ 2) 2 4 = q11EdgeS000G023082E0LogH2 := by
  have hBridge1 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt2 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge6 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge8 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E0LogH2 = N3.frac (47187050826178651582489211838880187194656482819910642557832182988008629216) (231592806440975795350229685661861533506084539765682536304193824810969778005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082E0LogH3 = N3.frac (13160922982539787581178669559396520121917338770661) (90282050472828893404650875825901443656791446512807) := rfl
  have hInt19 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90282050472828893404650875825901443656791446512807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46318561288195159070045937132372306701216907953136507260838764962193955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92386024505269815028401 : Int) * (13160922982539787581178669559396520121917338770661 : Int) * (46318561288195159070045937132372306701216907953136507260838764962193955601 : Int) = (173697907596698502488654941301576098687914973354827059398683605162934723 : Int) * 3591300012785439658945201 * 90282050472828893404650875825901443656791446512807 := rfl
  have hBridge23 : ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH3) = N3.frac (173697907596698502488654941301576098687914973354827059398683605162934723) (46318561288195159070045937132372306701216907953136507260838764962193955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46318561288195159070045937132372306701216907953136507260838764962193955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231592806440975795350229685661861533506084539765682536304193824810969778005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46318561288195159070045937132372306701216907953136507260838764962193955601 + (173697907596698502488654941301576098687914973354827059398683605162934723 : Int) * 5) * (231592806440975795350229685661861533506084539765682536304193824810969778005 : Int) = (47187050826178651582489211838880187194656482819910642557832182988008629216 : Int) * 5 * 46318561288195159070045937132372306701216907953136507260838764962193955601 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH3)) = N3.frac (47187050826178651582489211838880187194656482819910642557832182988008629216) (231592806440975795350229685661861533506084539765682536304193824810969778005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231592806440975795350229685661861533506084539765682536304193824810969778005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231592806440975795350229685661861533506084539765682536304193824810969778005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47187050826178651582489211838880187194656482819910642557832182988008629216 : Int) * 231592806440975795350229685661861533506084539765682536304193824810969778005 = (47187050826178651582489211838880187194656482819910642557832182988008629216 : Int) * 231592806440975795350229685661861533506084539765682536304193824810969778005 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH3)) = q11EdgeS000G023082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082E0LogY ^ 2) 2 3 q11EdgeS000G023082E0LogH3 q11EdgeS000G023082E0LogH2 q11EdgeS000G023082E0LogH3_exact hBridge32
theorem q11EdgeS000G023082E0LogH1_exact : hsum (q11EdgeS000G023082E0LogY ^ 2) 1 5 = q11EdgeS000G023082E0LogH1 := by
  have hBridge1 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt2 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge6 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge8 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E0LogH1 = N3.frac (844797520834368485566350982978886561379905599141165950663628441903756641172410369495979611785194853) (2495157746197476678114454177341536131473816856113485804944714269649089426610482481649209702290312015) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082E0LogH2 = N3.frac (47187050826178651582489211838880187194656482819910642557832182988008629216) (231592806440975795350229685661861533506084539765682536304193824810969778005) := rfl
  have hInt19 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (231592806440975795350229685661861533506084539765682536304193824810969778005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (831719248732492226038151392447178710491272285371161934981571423216363142203494160549736567430104005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92386024505269815028401 : Int) * (47187050826178651582489211838880187194656482819910642557832182988008629216 : Int) * (831719248732492226038151392447178710491272285371161934981571423216363142203494160549736567430104005 : Int) = (4359424033958753176066530177235950296211104590001338560685672895797832989638736315414348118363616 : Int) * 3591300012785439658945201 * 231592806440975795350229685661861533506084539765682536304193824810969778005 := rfl
  have hBridge23 : ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH2) = N3.frac (4359424033958753176066530177235950296211104590001338560685672895797832989638736315414348118363616) (831719248732492226038151392447178710491272285371161934981571423216363142203494160549736567430104005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (831719248732492226038151392447178710491272285371161934981571423216363142203494160549736567430104005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2495157746197476678114454177341536131473816856113485804944714269649089426610482481649209702290312015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 831719248732492226038151392447178710491272285371161934981571423216363142203494160549736567430104005 + (4359424033958753176066530177235950296211104590001338560685672895797832989638736315414348118363616 : Int) * 3) * (2495157746197476678114454177341536131473816856113485804944714269649089426610482481649209702290312015 : Int) = (844797520834368485566350982978886561379905599141165950663628441903756641172410369495979611785194853 : Int) * 3 * 831719248732492226038151392447178710491272285371161934981571423216363142203494160549736567430104005 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH2)) = N3.frac (844797520834368485566350982978886561379905599141165950663628441903756641172410369495979611785194853) (2495157746197476678114454177341536131473816856113485804944714269649089426610482481649209702290312015) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2495157746197476678114454177341536131473816856113485804944714269649089426610482481649209702290312015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2495157746197476678114454177341536131473816856113485804944714269649089426610482481649209702290312015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (844797520834368485566350982978886561379905599141165950663628441903756641172410369495979611785194853 : Int) * 2495157746197476678114454177341536131473816856113485804944714269649089426610482481649209702290312015 = (844797520834368485566350982978886561379905599141165950663628441903756641172410369495979611785194853 : Int) * 2495157746197476678114454177341536131473816856113485804944714269649089426610482481649209702290312015 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH2)) = q11EdgeS000G023082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082E0LogY ^ 2) 1 4 q11EdgeS000G023082E0LogH2 q11EdgeS000G023082E0LogH1 q11EdgeS000G023082E0LogH2_exact hBridge32
theorem q11EdgeS000G023082E0LogH0_exact : hsum (q11EdgeS000G023082E0LogY ^ 2) 0 6 = q11EdgeS000G023082E0LogH0 := by
  have hBridge1 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt2 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge6 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge8 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082E0LogH0 = N3.frac (3012969176760827317230263854694657066901640424021661142005547084274807355243836359036785740510688582252070112552656530303356) (2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082E0LogH1 = N3.frac (844797520834368485566350982978886561379905599141165950663628441903756641172410369495979611785194853) (2495157746197476678114454177341536131473816856113485804944714269649089426610482481649209702290312015) := rfl
  have hInt19 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2495157746197476678114454177341536131473816856113485804944714269649089426610482481649209702290312015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92386024505269815028401 : Int) * (844797520834368485566350982978886561379905599141165950663628441903756641172410369495979611785194853 : Int) * (2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 : Int) = (26015828153931718006936553413022745368767175947328180310421523619373996991920256600939401061050194376155670689524504673351 : Int) * 3591300012785439658945201 * 2495157746197476678114454177341536131473816856113485804944714269649089426610482481649209702290312015 := rfl
  have hBridge23 : ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH1) = N3.frac (26015828153931718006936553413022745368767175947328180310421523619373996991920256600939401061050194376155670689524504673351) (2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 + (26015828153931718006936553413022745368767175947328180310421523619373996991920256600939401061050194376155670689524504673351 : Int) * 1) * (2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 : Int) = (3012969176760827317230263854694657066901640424021661142005547084274807355243836359036785740510688582252070112552656530303356 : Int) * 1 * 2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH1)) = N3.frac (3012969176760827317230263854694657066901640424021661142005547084274807355243836359036785740510688582252070112552656530303356) (2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3012969176760827317230263854694657066901640424021661142005547084274807355243836359036785740510688582252070112552656530303356 : Int) * 2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 = (3012969176760827317230263854694657066901640424021661142005547084274807355243836359036785740510688582252070112552656530303356 : Int) * 2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082E0LogY ^ 2) * q11EdgeS000G023082E0LogH1)) = q11EdgeS000G023082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082E0LogY ^ 2) 0 5 q11EdgeS000G023082E0LogH1 q11EdgeS000G023082E0LogH0 q11EdgeS000G023082E0LogH1_exact hBridge32
theorem q11EdgeS000G023082E0LogP0_exact : (q11EdgeS000G023082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082E0LogP0 := by
  have hBridge1 : q11EdgeS000G023082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082E0LogP1_exact : (q11EdgeS000G023082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082E0LogP1 := by
  have hBridge1 : q11EdgeS000G023082E0LogP1 = N3.frac (92386024505269815028401) (3591300012785439658945201) := rfl
  have hBridge2 : q11EdgeS000G023082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt4 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge8 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge10 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92386024505269815028401 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1 * 3591300012785439658945201 := rfl
  have hBridge15 : (q11EdgeS000G023082E0LogP0 * (q11EdgeS000G023082E0LogY ^ 2)) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92386024505269815028401 : Int) * 3591300012785439658945201 = (92386024505269815028401 : Int) * 3591300012785439658945201 := rfl
  have hBridge19 : (q11EdgeS000G023082E0LogP0 * (q11EdgeS000G023082E0LogY ^ 2)) = q11EdgeS000G023082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E0LogY ^ 2) 0 q11EdgeS000G023082E0LogP0 q11EdgeS000G023082E0LogP1 q11EdgeS000G023082E0LogP0_exact hBridge19
theorem q11EdgeS000G023082E0LogP2_exact : (q11EdgeS000G023082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082E0LogP2 := by
  have hBridge1 : q11EdgeS000G023082E0LogP2 = N3.frac (8535177523888314770676416914082561032436616801) (12897435781832699057807267975128777665255920930401) := rfl
  have hBridge2 : q11EdgeS000G023082E0LogP1 = N3.frac (92386024505269815028401) (3591300012785439658945201) := rfl
  have hBridge3 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt4 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge8 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge10 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge9.trans hBridge8
  have hInt11 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12897435781832699057807267975128777665255920930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92386024505269815028401 : Int) * (92386024505269815028401 : Int) * (12897435781832699057807267975128777665255920930401 : Int) = (8535177523888314770676416914082561032436616801 : Int) * 3591300012785439658945201 * 3591300012785439658945201 := rfl
  have hBridge15 : (q11EdgeS000G023082E0LogP1 * (q11EdgeS000G023082E0LogY ^ 2)) = N3.frac (8535177523888314770676416914082561032436616801) (12897435781832699057807267975128777665255920930401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12897435781832699057807267975128777665255920930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12897435781832699057807267975128777665255920930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8535177523888314770676416914082561032436616801 : Int) * 12897435781832699057807267975128777665255920930401 = (8535177523888314770676416914082561032436616801 : Int) * 12897435781832699057807267975128777665255920930401 := rfl
  have hBridge19 : (q11EdgeS000G023082E0LogP1 * (q11EdgeS000G023082E0LogY ^ 2)) = q11EdgeS000G023082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E0LogY ^ 2) 1 q11EdgeS000G023082E0LogP1 q11EdgeS000G023082E0LogP2 q11EdgeS000G023082E0LogP1_exact hBridge19
theorem q11EdgeS000G023082E0LogP3_exact : (q11EdgeS000G023082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082E0LogP3 := by
  have hBridge1 : q11EdgeS000G023082E0LogP3 = N3.frac (788531119878773990452880410955830048367501482618306410149394168765201) (46318561288195159070045937132372306701216907953136507260838764962193955601) := rfl
  have hBridge2 : q11EdgeS000G023082E0LogP2 = N3.frac (8535177523888314770676416914082561032436616801) (12897435781832699057807267975128777665255920930401) := rfl
  have hBridge3 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt4 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge8 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge10 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge9.trans hBridge8
  have hInt11 : (12897435781832699057807267975128777665255920930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46318561288195159070045937132372306701216907953136507260838764962193955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8535177523888314770676416914082561032436616801 : Int) * (92386024505269815028401 : Int) * (46318561288195159070045937132372306701216907953136507260838764962193955601 : Int) = (788531119878773990452880410955830048367501482618306410149394168765201 : Int) * 12897435781832699057807267975128777665255920930401 * 3591300012785439658945201 := rfl
  have hBridge15 : (q11EdgeS000G023082E0LogP2 * (q11EdgeS000G023082E0LogY ^ 2)) = N3.frac (788531119878773990452880410955830048367501482618306410149394168765201) (46318561288195159070045937132372306701216907953136507260838764962193955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46318561288195159070045937132372306701216907953136507260838764962193955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46318561288195159070045937132372306701216907953136507260838764962193955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (788531119878773990452880410955830048367501482618306410149394168765201 : Int) * 46318561288195159070045937132372306701216907953136507260838764962193955601 = (788531119878773990452880410955830048367501482618306410149394168765201 : Int) * 46318561288195159070045937132372306701216907953136507260838764962193955601 := rfl
  have hBridge19 : (q11EdgeS000G023082E0LogP2 * (q11EdgeS000G023082E0LogY ^ 2)) = q11EdgeS000G023082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E0LogY ^ 2) 2 q11EdgeS000G023082E0LogP2 q11EdgeS000G023082E0LogP3 q11EdgeS000G023082E0LogP2_exact hBridge19
theorem q11EdgeS000G023082E0LogP4_exact : (q11EdgeS000G023082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082E0LogP4 := by
  have hBridge1 : q11EdgeS000G023082E0LogP4 = N3.frac (72849255364288264057841609434310889352029631054855494185878578338342944319548831494915473601) (166343849746498445207630278489435742098254457074232386996314284643272628440698832109947313486020801) := rfl
  have hBridge2 : q11EdgeS000G023082E0LogP3 = N3.frac (788531119878773990452880410955830048367501482618306410149394168765201) (46318561288195159070045937132372306701216907953136507260838764962193955601) := rfl
  have hBridge3 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt4 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge8 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge10 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge9.trans hBridge8
  have hInt11 : (46318561288195159070045937132372306701216907953136507260838764962193955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166343849746498445207630278489435742098254457074232386996314284643272628440698832109947313486020801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (788531119878773990452880410955830048367501482618306410149394168765201 : Int) * (92386024505269815028401 : Int) * (166343849746498445207630278489435742098254457074232386996314284643272628440698832109947313486020801 : Int) = (72849255364288264057841609434310889352029631054855494185878578338342944319548831494915473601 : Int) * 46318561288195159070045937132372306701216907953136507260838764962193955601 * 3591300012785439658945201 := rfl
  have hBridge15 : (q11EdgeS000G023082E0LogP3 * (q11EdgeS000G023082E0LogY ^ 2)) = N3.frac (72849255364288264057841609434310889352029631054855494185878578338342944319548831494915473601) (166343849746498445207630278489435742098254457074232386996314284643272628440698832109947313486020801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166343849746498445207630278489435742098254457074232386996314284643272628440698832109947313486020801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166343849746498445207630278489435742098254457074232386996314284643272628440698832109947313486020801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72849255364288264057841609434310889352029631054855494185878578338342944319548831494915473601 : Int) * 166343849746498445207630278489435742098254457074232386996314284643272628440698832109947313486020801 = (72849255364288264057841609434310889352029631054855494185878578338342944319548831494915473601 : Int) * 166343849746498445207630278489435742098254457074232386996314284643272628440698832109947313486020801 := rfl
  have hBridge19 : (q11EdgeS000G023082E0LogP3 * (q11EdgeS000G023082E0LogY ^ 2)) = q11EdgeS000G023082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E0LogY ^ 2) 3 q11EdgeS000G023082E0LogP3 q11EdgeS000G023082E0LogP4 q11EdgeS000G023082E0LogP3_exact hBridge19
theorem q11EdgeS000G023082E0LogP5_exact : (q11EdgeS000G023082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082E0LogP5 := by
  have hBridge1 : q11EdgeS000G023082E0LogP5 = N3.frac (6730253091275794089036772806174802532821231208274370128480522750073427153987186401942233756594973574301748180742001) (597390669721379119844665460256326864306574649614866592339025112131086671650383220487169267889927677575182888372626405126001) := rfl
  have hBridge2 : q11EdgeS000G023082E0LogP4 = N3.frac (72849255364288264057841609434310889352029631054855494185878578338342944319548831494915473601) (166343849746498445207630278489435742098254457074232386996314284643272628440698832109947313486020801) := rfl
  have hBridge3 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt4 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge8 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge10 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge9.trans hBridge8
  have hInt11 : (166343849746498445207630278489435742098254457074232386996314284643272628440698832109947313486020801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (597390669721379119844665460256326864306574649614866592339025112131086671650383220487169267889927677575182888372626405126001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72849255364288264057841609434310889352029631054855494185878578338342944319548831494915473601 : Int) * (92386024505269815028401 : Int) * (597390669721379119844665460256326864306574649614866592339025112131086671650383220487169267889927677575182888372626405126001 : Int) = (6730253091275794089036772806174802532821231208274370128480522750073427153987186401942233756594973574301748180742001 : Int) * 166343849746498445207630278489435742098254457074232386996314284643272628440698832109947313486020801 * 3591300012785439658945201 := rfl
  have hBridge15 : (q11EdgeS000G023082E0LogP4 * (q11EdgeS000G023082E0LogY ^ 2)) = N3.frac (6730253091275794089036772806174802532821231208274370128480522750073427153987186401942233756594973574301748180742001) (597390669721379119844665460256326864306574649614866592339025112131086671650383220487169267889927677575182888372626405126001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (597390669721379119844665460256326864306574649614866592339025112131086671650383220487169267889927677575182888372626405126001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (597390669721379119844665460256326864306574649614866592339025112131086671650383220487169267889927677575182888372626405126001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6730253091275794089036772806174802532821231208274370128480522750073427153987186401942233756594973574301748180742001 : Int) * 597390669721379119844665460256326864306574649614866592339025112131086671650383220487169267889927677575182888372626405126001 = (6730253091275794089036772806174802532821231208274370128480522750073427153987186401942233756594973574301748180742001 : Int) * 597390669721379119844665460256326864306574649614866592339025112131086671650383220487169267889927677575182888372626405126001 := rfl
  have hBridge19 : (q11EdgeS000G023082E0LogP4 * (q11EdgeS000G023082E0LogY ^ 2)) = q11EdgeS000G023082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E0LogY ^ 2) 4 q11EdgeS000G023082E0LogP4 q11EdgeS000G023082E0LogP5 q11EdgeS000G023082E0LogP4_exact hBridge19
theorem q11EdgeS000G023082E0LogP6_exact : (q11EdgeS000G023082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082E0LogP6 := by
  have hBridge1 : q11EdgeS000G023082E0LogP6 = N3.frac (621781327017273437852053940744840206888189772005470444686357909925909989862378999758226444730651558797865799406373744137865358081068570401) (2145409119808291193637701735144984508544563513177674996859949306657683731542152561101020183018123176702154493813021317103112554288642523099159271201) := rfl
  have hBridge2 : q11EdgeS000G023082E0LogP5 = N3.frac (6730253091275794089036772806174802532821231208274370128480522750073427153987186401942233756594973574301748180742001) (597390669721379119844665460256326864306574649614866592339025112131086671650383220487169267889927677575182888372626405126001) := rfl
  have hBridge3 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hInt4 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge8 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge10 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge9.trans hBridge8
  have hInt11 : (597390669721379119844665460256326864306574649614866592339025112131086671650383220487169267889927677575182888372626405126001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2145409119808291193637701735144984508544563513177674996859949306657683731542152561101020183018123176702154493813021317103112554288642523099159271201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6730253091275794089036772806174802532821231208274370128480522750073427153987186401942233756594973574301748180742001 : Int) * (92386024505269815028401 : Int) * (2145409119808291193637701735144984508544563513177674996859949306657683731542152561101020183018123176702154493813021317103112554288642523099159271201 : Int) = (621781327017273437852053940744840206888189772005470444686357909925909989862378999758226444730651558797865799406373744137865358081068570401 : Int) * 597390669721379119844665460256326864306574649614866592339025112131086671650383220487169267889927677575182888372626405126001 * 3591300012785439658945201 := rfl
  have hBridge15 : (q11EdgeS000G023082E0LogP5 * (q11EdgeS000G023082E0LogY ^ 2)) = N3.frac (621781327017273437852053940744840206888189772005470444686357909925909989862378999758226444730651558797865799406373744137865358081068570401) (2145409119808291193637701735144984508544563513177674996859949306657683731542152561101020183018123176702154493813021317103112554288642523099159271201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2145409119808291193637701735144984508544563513177674996859949306657683731542152561101020183018123176702154493813021317103112554288642523099159271201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2145409119808291193637701735144984508544563513177674996859949306657683731542152561101020183018123176702154493813021317103112554288642523099159271201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (621781327017273437852053940744840206888189772005470444686357909925909989862378999758226444730651558797865799406373744137865358081068570401 : Int) * 2145409119808291193637701735144984508544563513177674996859949306657683731542152561101020183018123176702154493813021317103112554288642523099159271201 = (621781327017273437852053940744840206888189772005470444686357909925909989862378999758226444730651558797865799406373744137865358081068570401 : Int) * 2145409119808291193637701735144984508544563513177674996859949306657683731542152561101020183018123176702154493813021317103112554288642523099159271201 := rfl
  have hBridge19 : (q11EdgeS000G023082E0LogP5 * (q11EdgeS000G023082E0LogY ^ 2)) = q11EdgeS000G023082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E0LogY ^ 2) 5 q11EdgeS000G023082E0LogP5 q11EdgeS000G023082E0LogP6 q11EdgeS000G023082E0LogP5_exact hBridge19
def q11EdgeS000G023082E0LogPositive : QI := ⟨((1930596841733 : Rat) / 1099511627776), ((1930596841945 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082E0LogPositive_exact : logPos q11EdgeS000G023082E0LogArgument q11EdgeS000G023082E0LogK = q11EdgeS000G023082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082E0LogArgument q11EdgeS000G023082E0LogK q11EdgeS000G023082E0LogDown q11EdgeS000G023082E0LogUp q11EdgeS000G023082E0LogY q11EdgeS000G023082E0LogH0 q11EdgeS000G023082E0LogP6 q11EdgeS000G023082E0LogPositive
    q11EdgeS000G023082E0LogDown_exact q11EdgeS000G023082E0LogUp_exact q11EdgeS000G023082E0LogY_exact q11EdgeS000G023082E0LogH0_exact q11EdgeS000G023082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E0LogDown = N3.frac (795560933575) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082E0LogUp = N3.frac (99445116697) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G023082E0LogY = N3.frac (-303950694201) (1895072561351) := rfl
  have hBridge7 : q11EdgeS000G023082E0LogH0 = N3.frac (3012969176760827317230263854694657066901640424021661142005547084274807355243836359036785740510688582252070112552656530303356) (2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005) := rfl
  have hBridge8 : q11EdgeS000G023082E0LogP6 = N3.frac (621781327017273437852053940744840206888189772005470444686357909925909989862378999758226444730651558797865799406373744137865358081068570401) (2145409119808291193637701735144984508544563513177674996859949306657683731542152561101020183018123176702154493813021317103112554288642523099159271201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795560933575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795560933574 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895072561351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895072561350 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303950694201 : Int) * 1 < (0 : Int) * 1895072561351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303950694200 rfl
  have hBridge16 : q11EdgeS000G023082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G023082E0LogY) = N3.frac (303950694201) (1895072561351) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303950694201) (1895072561351))
  have hInt18 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303950694201 : Int) * (3012969176760827317230263854694657066901640424021661142005547084274807355243836359036785740510688582252070112552656530303356 : Int) * (5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755 : Int) = (-915794072882668939615223147200839208370384107067067900373772477658119146281904878955675305523921642836041198679704156552421049320038556 : Int) * 1895072561351 * 2986953348606895599223327301281634321532873248074332961695125560655433358251916102435846339449638387875914441863132025630005 := rfl
  have hBridge22 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogH0) = N3.frac (-915794072882668939615223147200839208370384107067067900373772477658119146281904878955675305523921642836041198679704156552421049320038556) (5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-915794072882668939615223147200839208370384107067067900373772477658119146281904878955675305523921642836041198679704156552421049320038556 : Int) * (5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755 : Int) = (-1831588145765337879230446294401678416740768214134135800747544955316238292563809757911350611047843285672082397359408313104842098640077112 : Int) * 1 * 5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogH0)) = N3.frac (-1831588145765337879230446294401678416740768214134135800747544955316238292563809757911350611047843285672082397359408313104842098640077112) (5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2145409119808291193637701735144984508544563513177674996859949306657683731542152561101020183018123176702154493813021317103112554288642523099159271201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4065705955820892822413456542342182807948761922043915597450415014795793266098470523189714846891301482125768685830357189878559091630221826018338942629577519952551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303950694201 : Int) * (621781327017273437852053940744840206888189772005470444686357909925909989862378999758226444730651558797865799406373744137865358081068570401 : Int) * (4065705955820892822413456542342182807948761922043915597450415014795793266098470523189714846891301482125768685830357189878559091630221826018338942629577519952551 : Int) = (188990865988119258153369625623091899892481743189290657632006658436327769895310969429876939036437699759654078766803113234763729839010237209266590944601 : Int) * 1895072561351 * 2145409119808291193637701735144984508544563513177674996859949306657683731542152561101020183018123176702154493813021317103112554288642523099159271201 := rfl
  have hBridge32 : ((-q11EdgeS000G023082E0LogY) * q11EdgeS000G023082E0LogP6) = N3.frac (188990865988119258153369625623091899892481743189290657632006658436327769895310969429876939036437699759654078766803113234763729839010237209266590944601) (4065705955820892822413456542342182807948761922043915597450415014795793266098470523189714846891301482125768685830357189878559091630221826018338942629577519952551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895072561351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303950694201 : Int) * (-303950694201 : Int) * (3591300012785439658945201 : Int) = (92386024505269815028401 : Int) * 1895072561351 * 1895072561351 := rfl
  have hBridge37 : (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) = N3.frac (92386024505269815028401) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G023082E0LogY ^ 2) = (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogY) := pow_two q11EdgeS000G023082E0LogY
  have hBridge39 : (q11EdgeS000G023082E0LogY ^ 2) = N3.frac (92386024505269815028401) (3591300012785439658945201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3591300012785439658945201 - (92386024505269815028401 : Int) * 1) * (3591300012785439658945201 : Int) = (3498913988280169843916800 : Int) * 1 * 3591300012785439658945201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G023082E0LogY ^ 2)) = N3.frac (3498913988280169843916800) (3591300012785439658945201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4065705955820892822413456542342182807948761922043915597450415014795793266098470523189714846891301482125768685830357189878559091630221826018338942629577519952551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3591300012785439658945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3961115860666363796787961475559606230514093678272948626256586489658946207209649910122560503361632865531033918389558724814127545074719779000877204283155336396800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3498913988280169843916800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (188990865988119258153369625623091899892481743189290657632006658436327769895310969429876939036437699759654078766803113234763729839010237209266590944601 : Int) * 3591300012785439658945201 * (3961115860666363796787961475559606230514093678272948626256586489658946207209649910122560503361632865531033918389558724814127545074719779000877204283155336396800 : Int) = (188990865988119258153369625623091899892481743189290657632006658436327769895310969429876939036437699759654078766803113234763729839010237209266590944601 : Int) * 4065705955820892822413456542342182807948761922043915597450415014795793266098470523189714846891301482125768685830357189878559091630221826018338942629577519952551 * (3498913988280169843916800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G023082E0LogY) * q11EdgeS000G023082E0LogP6) / ((1 : Rat) - (q11EdgeS000G023082E0LogY ^ 2))) = N3.frac (188990865988119258153369625623091899892481743189290657632006658436327769895310969429876939036437699759654078766803113234763729839010237209266590944601) (3961115860666363796787961475559606230514093678272948626256586489658946207209649910122560503361632865531033918389558724814127545074719779000877204283155336396800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3961115860666363796787961475559606230514093678272948626256586489658946207209649910122560503361632865531033918389558724814127545074719779000877204283155336396800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (188990865988119258153369625623091899892481743189290657632006658436327769895310969429876939036437699759654078766803113234763729839010237209266590944601 : Int) * (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) = (188990865988119258153369625623091899892481743189290657632006658436327769895310969429876939036437699759654078766803113234763729839010237209266590944601 : Int) * 1 * 3961115860666363796787961475559606230514093678272948626256586489658946207209649910122560503361632865531033918389558724814127545074719779000877204283155336396800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G023082E0LogY) * q11EdgeS000G023082E0LogP6) / ((1 : Rat) - (q11EdgeS000G023082E0LogY ^ 2)))) = N3.frac (188990865988119258153369625623091899892481743189290657632006658436327769895310969429876939036437699759654078766803113234763729839010237209266590944601) (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G023082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G023082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G023082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G023082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((99445116697 : Int) * 1099511627776 - (795560933575 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G023082E0LogUp - q11EdgeS000G023082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795560933575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795560933575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795560933575 : Int) = (1 : Int) * 1099511627776 * (795560933575 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G023082E0LogUp - q11EdgeS000G023082E0LogDown) / q11EdgeS000G023082E0LogDown) = N3.frac (1) (795560933575) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1831588145765337879230446294401678416740768214134135800747544955316238292563809757911350611047843285672082397359408313104842098640077112 : Int) * 1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 - (188990865988119258153369625623091899892481743189290657632006658436327769895310969429876939036437699759654078766803113234763729839010237209266590944601 : Int) * 5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755) * (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) = (-640856938587638809598579163700210382604380945688673286814135998408918236464776975629214592524480749450266063784996299684946104536526287773584518210282202172761 : Int) * 5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755 * 1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082E0LogY) * q11EdgeS000G023082E0LogP6) / ((1 : Rat) - (q11EdgeS000G023082E0LogY ^ 2))))) = N3.frac (-640856938587638809598579163700210382604380945688673286814135998408918236464776975629214592524480749450266063784996299684946104536526287773584518210282202172761) (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G023082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (37776144606269491165046324496837675385609566481332288992467751404370748588654040433145146401993111281690921005149447677747035456416318693169376414138368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-640856938587638809598579163700210382604380945688673286814135998408918236464776975629214592524480749450266063784996299684946104536526287773584518210282202172761 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400) * (37776144606269491165046324496837675385609566481332288992467751404370748588654040433145146401993111281690921005149447677747035456416318693169376414138368000000000000000000000 : Int) = (66329908322346077721672891090279437771642292409806288653137381119845628167405520201703907605552651102593730088106337925183520760898189057218308083692005731877497106851031243 : Int) * 1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082E0LogY) * q11EdgeS000G023082E0LogP6) / ((1 : Rat) - (q11EdgeS000G023082E0LogY ^ 2))))) + ((q11EdgeS000G023082E0LogK : Rat) * L2.lo)) = N3.frac (66329908322346077721672891090279437771642292409806288653137381119845628167405520201703907605552651102593730088106337925183520760898189057218308083692005731877497106851031243) (37776144606269491165046324496837675385609566481332288992467751404370748588654040433145146401993111281690921005149447677747035456416318693169376414138368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1831588145765337879230446294401678416740768214134135800747544955316238292563809757911350611047843285672082397359408313104842098640077112 : Int) * 1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 + (188990865988119258153369625623091899892481743189290657632006658436327769895310969429876939036437699759654078766803113234763729839010237209266590944601 : Int) * 5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755) * (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) = (-640856938209657077622340647393471131358197145903709800435554683144904919592121435838592653664726871377390664265688142151339878066998828095564043791749020283559 : Int) * 5660493332980416050840800835108393218722653198774652994160387367002842004577346240146660212658283615382743605702897188385730554788936755 * 1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082E0LogY) * q11EdgeS000G023082E0LogP6) / ((1 : Rat) - (q11EdgeS000G023082E0LogY ^ 2))))) = N3.frac (-640856938209657077622340647393471131358197145903709800435554683144904919592121435838592653664726871377390664265688142151339878066998828095564043791749020283559) (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795560933575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-640856938209657077622340647393471131358197145903709800435554683144904919592121435838592653664726871377390664265688142151339878066998828095564043791749020283559 : Int) * 795560933575 + (1 : Int) * 1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400) * (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) = (-640856938207167566326916450258435256758338966064782750668326582344017383697596635229444259741767668268834710770488241857272978865302360765937274430306474160807 : Int) * 1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 * 795560933575 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082E0LogY) * q11EdgeS000G023082E0LogP6) / ((1 : Rat) - (q11EdgeS000G023082E0LogY ^ 2))))) + ((q11EdgeS000G023082E0LogUp - q11EdgeS000G023082E0LogDown) / q11EdgeS000G023082E0LogDown)) = N3.frac (-640856938207167566326916450258435256758338966064782750668326582344017383697596635229444259741767668268834710770488241857272978865302360765937274430306474160807) (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G023082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (37776144606269491165046324496837675385609566481332288992467751404370748588654040433145146401993111281690921005149447677747035456416318693169376414138368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-640856938207167566326916450258435256758338966064782750668326582344017383697596635229444259741767668268834710770488241857272978865302360765937274430306474160807 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400) * (37776144606269491165046324496837675385609566481332288992467751404370748588654040433145146401993111281690921005149447677747035456416318693169376414138368000000000000000000000 : Int) = (66329908329602990778572999184166283771192614405297887650092881848115401187321391252238322890539672664151789661652757204777363773685211935767281836621460681837353441659852597 : Int) * 1980557930333181898393980737779803115257046839136474313128293244829473103604824955061280251680816432765516959194779362407063772537359889500438602141577668198400 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082E0LogY) * q11EdgeS000G023082E0LogP6) / ((1 : Rat) - (q11EdgeS000G023082E0LogY ^ 2))))) + ((q11EdgeS000G023082E0LogUp - q11EdgeS000G023082E0LogDown) / q11EdgeS000G023082E0LogDown)) + ((q11EdgeS000G023082E0LogK : Rat) * L2.hi)) = N3.frac (66329908329602990778572999184166283771192614405297887650092881848115401187321391252238322890539672664151789661652757204777363773685211935767281836621460681837353441659852597) (37776144606269491165046324496837675385609566481332288992467751404370748588654040433145146401993111281690921005149447677747035456416318693169376414138368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (37776144606269491165046324496837675385609566481332288992467751404370748588654040433145146401993111281690921005149447677747035456416318693169376414138368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930596841733 : Int) * 37776144606269491165046324496837675385609566481332288992467751404370748588654040433145146401993111281690921005149447677747035456416318693169376414138368000000000000000000000 ≤ (66329908322346077721672891090279437771642292409806288653137381119845628167405520201703907605552651102593730088106337925183520760898189057218308083692005731877497106851031243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22602796654189240250425549577213134418867270878519077304813766716821726063812324495292893030129544383873993173097618284942902677484738520262552836037312578507963535162605568 rfl
  have hInt115 : (66329908322346077721672891090279437771642292409806288653137381119845628167405520201703907605552651102593730088106337925183520760898189057218308083692005731877497106851031243 : Int) * 1099511627776 < ((1930596841733 : Int)+1) * 37776144606269491165046324496837675385609566481332288992467751404370748588654040433145146401993111281690921005149447677747035456416318693169376414138368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15173347952080250914620774919624540966742295602813211687653984687549022524841715937852253371863566897816927832051829392804132778931580172906823578101055421492036464837394431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082E0LogY) * q11EdgeS000G023082E0LogP6) / ((1 : Rat) - (q11EdgeS000G023082E0LogY ^ 2))))) + ((q11EdgeS000G023082E0LogK : Rat) * L2.lo))) = N3.frac (1930596841733) 1099511627776 := root129_rdn_cert (1930596841733 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (37776144606269491165046324496837675385609566481332288992467751404370748588654040433145146401993111281690921005149447677747035456416318693169376414138368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930596841945 : Int)-1) * 37776144606269491165046324496837675385609566481332288992467751404370748588654040433145146401993111281690921005149447677747035456416318693169376414138368000000000000000000000 < (66329908329602990778572999184166283771192614405297887650092881848115401187321391252238322890539672664151789661652757204777363773685211935767281836621460681837353441659852597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30896572552472563365529760464671929343153289792997573871169813580340419207819897806122014392294532389093512288979749417181928975976778279288789979663929119260380235690934271 rfl
  have hInt119 : (66329908329602990778572999184166283771192614405297887650092881848115401187321391252238322890539672664151789661652757204777363773685211935767281836621460681837353441659852597 : Int) * 1099511627776 ≤ (1930596841945 : Int) * 37776144606269491165046324496837675385609566481332288992467751404370748588654040433145146401993111281690921005149447677747035456416318693169376414138368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6879572053796927799516564032165746042456276688334715121297937824030329380834142627023132009698578892597408716169698260565106480439540413880586434474438880739619764309065728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082E0LogY) * q11EdgeS000G023082E0LogP6) / ((1 : Rat) - (q11EdgeS000G023082E0LogY ^ 2))))) + ((q11EdgeS000G023082E0LogUp - q11EdgeS000G023082E0LogDown) / q11EdgeS000G023082E0LogDown)) + ((q11EdgeS000G023082E0LogK : Rat) * L2.hi))) = N3.frac (1930596841945) 1099511627776 := root129_rup_cert (1930596841945 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G023082E0LogPositive.lo = N3.frac (1930596841733) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G023082E0LogPositive.hi = N3.frac (1930596841945) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930596841733 : Int) * 1099511627776 = (1930596841733 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G023082E0LogY) * q11EdgeS000G023082E0LogP6) / ((1 : Rat) - (q11EdgeS000G023082E0LogY ^ 2))))) + ((q11EdgeS000G023082E0LogK : Rat) * L2.lo))) = q11EdgeS000G023082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930596841945 : Int) * 1099511627776 = (1930596841945 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G023082E0LogY * q11EdgeS000G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G023082E0LogY) * q11EdgeS000G023082E0LogP6) / ((1 : Rat) - (q11EdgeS000G023082E0LogY ^ 2))))) + ((q11EdgeS000G023082E0LogUp - q11EdgeS000G023082E0LogDown) / q11EdgeS000G023082E0LogDown)) + ((q11EdgeS000G023082E0LogK : Rat) * L2.hi))) = q11EdgeS000G023082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G023082E0LogValue : QI := ⟨((1930596841733 : Rat) / 1099511627776), ((1930596841945 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082E0LogValue_exact : logI q11EdgeS000G023082E0LogArgument = q11EdgeS000G023082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082E0LogArgument q11EdgeS000G023082E0LogK q11EdgeS000G023082E0LogPositive q11EdgeS000G023082E0LogValue q11EdgeS000G023082E0LogK_exact q11EdgeS000G023082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E0LogArgument = N3.frac (9050359544666424035676005047366641179295361) (1563515617557413544393917181292284025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt7 : (0 : Int) * 1563515617557413544393917181292284025000000 < (9050359544666424035676005047366641179295361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9050359544666424035676005047366641179295360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082E0LogPositive.lo = N3.frac (1930596841733) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G023082E0LogPositive.hi = N3.frac (1930596841945) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G023082E0LogValue.lo = N3.frac (1930596841733) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G023082E0LogValue.hi = N3.frac (1930596841945) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930596841733 : Int) * 1099511627776 = (1930596841733 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G023082E0LogPositive.lo = q11EdgeS000G023082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930596841945 : Int) * 1099511627776 = (1930596841945 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G023082E0LogPositive.hi = q11EdgeS000G023082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082E0AtanMagnitude : Rat := ((3007938991609330972481 : Rat) / 51600071925000000000)
def q11EdgeS000G023082E0AtanReduced : Rat := ((51600071925000000000 : Rat) / 3007938991609330972481)
def q11EdgeS000G023082E0AtanRatio : Rat := ((51600071925000000000 : Rat) / 3007938991609330972481)
def q11EdgeS000G023082E0AtanDown : Rat := ((9430856017 : Rat) / 549755813888)
def q11EdgeS000G023082E0AtanUp : Rat := ((18861712035 : Rat) / 1099511627776)
def q11EdgeS000G023082E0AtanIndex : Nat := 0
theorem q11EdgeS000G023082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082E0AtanArgument = q11EdgeS000G023082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082E0AtanArgument = N3.frac (3007938991609330972481) (51600071925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (0 : Int) * 51600071925000000000 ≤ (3007938991609330972481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007938991609330972481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082E0AtanMagnitude = N3.frac (3007938991609330972481) (51600071925000000000) := rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007938991609330972481 : Int) * 51600071925000000000 = (3007938991609330972481 : Int) * 51600071925000000000 := rfl
  have hBridge11 : q11EdgeS000G023082E0AtanArgument = q11EdgeS000G023082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082E0AtanMagnitude = q11EdgeS000G023082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G023082E0AtanMagnitude = N3.frac (3007938991609330972481) (51600071925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt5 : (1 : Int) * 51600071925000000000 < (3007938991609330972481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2956338919684330972480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (51600071925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007938991609330972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007938991609330972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 51600071925000000000 * (3007938991609330972481 : Int) = (51600071925000000000 : Int) * 1 * (3007938991609330972481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082E0AtanMagnitude) = N3.frac (51600071925000000000) (3007938991609330972481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082E0AtanReduced = N3.frac (51600071925000000000) (3007938991609330972481) := rfl
  have hInt14 : (3007938991609330972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007938991609330972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (51600071925000000000 : Int) * 3007938991609330972481 = (51600071925000000000 : Int) * 3007938991609330972481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082E0AtanMagnitude) = q11EdgeS000G023082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082E0AtanIndex_exact : atIdx q11EdgeS000G023082E0AtanReduced = q11EdgeS000G023082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G023082E0AtanReduced = N3.frac (51600071925000000000) (3007938991609330972481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007938991609330972481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007938991609330972480 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (51600071925000000000 : Int) * 8 < (1 : Int) * 3007938991609330972481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2595138416209330972480 rfl
  have hBridge13 : q11EdgeS000G023082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082E0AtanIndex]
theorem q11EdgeS000G023082E0AtanRatio_exact : (q11EdgeS000G023082E0AtanReduced - (q11EdgeS000G023082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082E0AtanReduced * ((q11EdgeS000G023082E0AtanIndex : Rat) / 4)) = q11EdgeS000G023082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G023082E0AtanReduced = N3.frac (51600071925000000000) (3007938991609330972481) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007938991609330972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007938991609330972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((51600071925000000000 : Int) * 1 - (0 : Int) * 3007938991609330972481) * (3007938991609330972481 : Int) = (51600071925000000000 : Int) * 3007938991609330972481 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082E0AtanReduced - ((q11EdgeS000G023082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (51600071925000000000) (3007938991609330972481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007938991609330972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51600071925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007938991609330972481 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082E0AtanReduced * ((q11EdgeS000G023082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082E0AtanReduced * ((q11EdgeS000G023082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007938991609330972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007938991609330972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (51600071925000000000 : Int) * 1 * (3007938991609330972481 : Int) = (51600071925000000000 : Int) * 3007938991609330972481 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082E0AtanReduced - ((q11EdgeS000G023082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082E0AtanReduced * ((q11EdgeS000G023082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (51600071925000000000) (3007938991609330972481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082E0AtanRatio = N3.frac (51600071925000000000) (3007938991609330972481) := rfl
  have hInt35 : (3007938991609330972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007938991609330972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (51600071925000000000 : Int) * 3007938991609330972481 = (51600071925000000000 : Int) * 3007938991609330972481 := rfl
  have hBridge38 : ((q11EdgeS000G023082E0AtanReduced - ((q11EdgeS000G023082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082E0AtanReduced * ((q11EdgeS000G023082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082E0AtanDown_exact : rdn q11EdgeS000G023082E0AtanRatio = q11EdgeS000G023082E0AtanDown := by
  have hBridge1 : q11EdgeS000G023082E0AtanRatio = N3.frac (51600071925000000000) (3007938991609330972481) := rfl
  have hInt2 : 0 < (3007938991609330972481 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18861712034 : Int) * 3007938991609330972481 ≤ (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39884758466199463646 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 < ((18861712034 : Int)+1) * 3007938991609330972481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2968054233143131508834 rfl
  have hBridge5 : (rdn q11EdgeS000G023082E0AtanRatio) = N3.frac (18861712034) 1099511627776 := root129_rdn_cert (18861712034 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18861712034 : Int) * 549755813888 = (9430856017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082E0AtanRatio) = q11EdgeS000G023082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082E0AtanUp_exact : rup q11EdgeS000G023082E0AtanRatio = q11EdgeS000G023082E0AtanUp := by
  have hBridge1 : q11EdgeS000G023082E0AtanRatio = N3.frac (51600071925000000000) (3007938991609330972481) := rfl
  have hInt2 : 0 < (3007938991609330972481 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18861712035 : Int)-1) * 3007938991609330972481 < (51600071925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39884758466199463645 rfl
  have hInt4 : (51600071925000000000 : Int) * 1099511627776 ≤ (18861712035 : Int) * 3007938991609330972481 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2968054233143131508835 rfl
  have hBridge5 : (rup q11EdgeS000G023082E0AtanRatio) = N3.frac (18861712035) 1099511627776 := root129_rup_cert (18861712035 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082E0AtanUp = N3.frac (18861712035) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18861712035 : Int) * 1099511627776 = (18861712035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082E0AtanRatio) = q11EdgeS000G023082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082E0AtanH0 : Rat := ((794266538453792706504039669686151044576258724015964937071172246734672315716907386430929639811932561312731524157866797647 : Rat) / (315 * 2 ^ 390))
def q11EdgeS000G023082E0AtanH1 : Rat := ((875933775379895699404950642672814851896371419307839816090152162814496917461776648658868930560017 : Rat) / (315 * 2 ^ 312))
def q11EdgeS000G023082E0AtanH2 : Rat := ((1738874573252727637992732616349579889467911118096254398463271978410324367 : Rat) / (315 * 2 ^ 234))
def q11EdgeS000G023082E0AtanH3 : Rat := ((821906550833809891706212640037846751294440403805 : Rat) / (63 * 2 ^ 156))
def q11EdgeS000G023082E0AtanH4 : Rat := ((302158684957573614954853 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G023082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082E0AtanP1 : Rat := ((88941045213385104289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G023082E0AtanP2 : Rat := ((7910509523649413371328486742427406195521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G023082E0AtanP3 : Rat := ((703568985203815938565986433254739569678538011488013309689569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G023082E0AtanP4 : Rat := ((62576160923748068845936796801162720698281225593355724524119292621133735280461441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G023082E0AtanP5 : Rat := ((5565589157999139184608790958900644853266970660815521422196244773438773652435138912983228251828220449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G023082E0AtanP6 : Rat := ((495009316940727371088927797551148686854650449360996664327243489690692062570451942622029943946253343848685180423147405761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G023082E0AtanH6_exact : hsum (-q11EdgeS000G023082E0AtanDown ^ 2) 6 0 = q11EdgeS000G023082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge8 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (-88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082E0AtanH5_exact : hsum (-q11EdgeS000G023082E0AtanDown ^ 2) 5 1 = q11EdgeS000G023082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge8 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (-88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-88941045213385104289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH6)) = q11EdgeS000G023082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082E0AtanDown ^ 2) 5 0 q11EdgeS000G023082E0AtanH6 q11EdgeS000G023082E0AtanH5 q11EdgeS000G023082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_738be1d91d6ce553 : q11EdgeS000G023082E0AtanH4 = N3.frac (302158684957573614954853) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanH4_exact : hsum (-q11EdgeS000G023082E0AtanDown ^ 2) 4 2 = q11EdgeS000G023082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge8 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (-88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E0AtanH4 = N3.frac (302158684957573614954853) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_738be1d91d6ce553
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-88941045213385104289 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-8085549564853191299 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH5) = N3.frac (-8085549564853191299) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-8085549564853191299 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302158684957573614954853 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH5)) = N3.frac (302158684957573614954853) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302158684957573614954853 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302158684957573614954853 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH5)) = q11EdgeS000G023082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082E0AtanDown ^ 2) 4 1 q11EdgeS000G023082E0AtanH5 q11EdgeS000G023082E0AtanH4 q11EdgeS000G023082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_978da4c6dc710db0 : q11EdgeS000G023082E0AtanH3 = N3.frac (821906550833809891706212640037846751294440403805) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanH3_exact : hsum (-q11EdgeS000G023082E0AtanDown ^ 2) 3 3 = q11EdgeS000G023082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge8 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (-88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E0AtanH3 = N3.frac (821906550833809891706212640037846751294440403805) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_978da4c6dc710db0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082E0AtanH4 = N3.frac (302158684957573614954853) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_738be1d91d6ce553
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-88941045213385104289 : Int) * (302158684957573614954853 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-26874309260428540480011195008921037431664517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH4) = N3.frac (-26874309260428540480011195008921037431664517) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-26874309260428540480011195008921037431664517 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821906550833809891706212640037846751294440403805 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH4)) = N3.frac (821906550833809891706212640037846751294440403805) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821906550833809891706212640037846751294440403805 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821906550833809891706212640037846751294440403805 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH4)) = q11EdgeS000G023082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082E0AtanDown ^ 2) 3 2 q11EdgeS000G023082E0AtanH4 q11EdgeS000G023082E0AtanH3 q11EdgeS000G023082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7b40543750d3b652 : q11EdgeS000G023082E0AtanH2 = N3.frac (1738874573252727637992732616349579889467911118096254398463271978410324367) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanH2_exact : hsum (-q11EdgeS000G023082E0AtanDown ^ 2) 2 4 = q11EdgeS000G023082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge8 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (-88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E0AtanH2 = N3.frac (1738874573252727637992732616349579889467911118096254398463271978410324367) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7b40543750d3b652
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082E0AtanH3 = N3.frac (821906550833809891706212640037846751294440403805) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_978da4c6dc710db0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-88941045213385104289 : Int) * (821906550833809891706212640037846751294440403805 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-73101227698887288165172188846104909953668578136602687536825197419645 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH3) = N3.frac (-73101227698887288165172188846104909953668578136602687536825197419645) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-73101227698887288165172188846104909953668578136602687536825197419645 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1738874573252727637992732616349579889467911118096254398463271978410324367 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH3)) = N3.frac (1738874573252727637992732616349579889467911118096254398463271978410324367) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1738874573252727637992732616349579889467911118096254398463271978410324367 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1738874573252727637992732616349579889467911118096254398463271978410324367 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH3)) = q11EdgeS000G023082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082E0AtanDown ^ 2) 2 3 q11EdgeS000G023082E0AtanH3 q11EdgeS000G023082E0AtanH2 q11EdgeS000G023082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5e783c08d04203e2 : q11EdgeS000G023082E0AtanH1 = N3.frac (875933775379895699404950642672814851896371419307839816090152162814496917461776648658868930560017) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanH1_exact : hsum (-q11EdgeS000G023082E0AtanDown ^ 2) 1 5 = q11EdgeS000G023082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge8 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (-88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E0AtanH1 = N3.frac (875933775379895699404950642672814851896371419307839816090152162814496917461776648658868930560017) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5e783c08d04203e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082E0AtanH2 = N3.frac (1738874573252727637992732616349579889467911118096254398463271978410324367) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7b40543750d3b652
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-88941045213385104289 : Int) * (1738874573252727637992732616349579889467911118096254398463271978410324367 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-154657322040076577382478998290507608644107440006046583439121643835391940439201936486612910063 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH2) = N3.frac (-154657322040076577382478998290507608644107440006046583439121643835391940439201936486612910063) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-154657322040076577382478998290507608644107440006046583439121643835391940439201936486612910063 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875933775379895699404950642672814851896371419307839816090152162814496917461776648658868930560017 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH2)) = N3.frac (875933775379895699404950642672814851896371419307839816090152162814496917461776648658868930560017) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875933775379895699404950642672814851896371419307839816090152162814496917461776648658868930560017 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875933775379895699404950642672814851896371419307839816090152162814496917461776648658868930560017 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH2)) = q11EdgeS000G023082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082E0AtanDown ^ 2) 1 4 q11EdgeS000G023082E0AtanH2 q11EdgeS000G023082E0AtanH1 q11EdgeS000G023082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_269387d3ce92738e : q11EdgeS000G023082E0AtanH0 = N3.frac (794266538453792706504039669686151044576258724015964937071172246734672315716907386430929639811932561312731524157866797647) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanH0_exact : hsum (-q11EdgeS000G023082E0AtanDown ^ 2) 0 6 = q11EdgeS000G023082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge8 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (-88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082E0AtanH0 = N3.frac (794266538453792706504039669686151044576258724015964937071172246734672315716907386430929639811932561312731524157866797647) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_269387d3ce92738e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082E0AtanH1 = N3.frac (875933775379895699404950642672814851896371419307839816090152162814496917461776648658868930560017) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5e783c08d04203e2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-88941045213385104289 : Int) * (875933775379895699404950642672814851896371419307839816090152162814496917461776648658868930560017 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-77906465519994415505778732744209734148819676618467754665348294921435196476379495181967886547338005930096126718612913 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH1) = N3.frac (-77906465519994415505778732744209734148819676618467754665348294921435196476379495181967886547338005930096126718612913) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-77906465519994415505778732744209734148819676618467754665348294921435196476379495181967886547338005930096126718612913 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794266538453792706504039669686151044576258724015964937071172246734672315716907386430929639811932561312731524157866797647 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH1)) = N3.frac (794266538453792706504039669686151044576258724015964937071172246734672315716907386430929639811932561312731524157866797647) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794266538453792706504039669686151044576258724015964937071172246734672315716907386430929639811932561312731524157866797647 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794266538453792706504039669686151044576258724015964937071172246734672315716907386430929639811932561312731524157866797647 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082E0AtanDown ^ 2)) * q11EdgeS000G023082E0AtanH1)) = q11EdgeS000G023082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082E0AtanDown ^ 2) 0 5 q11EdgeS000G023082E0AtanH1 q11EdgeS000G023082E0AtanH0 q11EdgeS000G023082E0AtanH1_exact hBridge33
theorem q11EdgeS000G023082E0AtanP0_exact : (q11EdgeS000G023082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G023082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4dad9521305f50ca : q11EdgeS000G023082E0AtanP1 = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanP1_exact : (q11EdgeS000G023082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G023082E0AtanP1 = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4dad9521305f50ca
  have hBridge2 : q11EdgeS000G023082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge10 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (88941045213385104289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E0AtanP0 * (q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88941045213385104289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (88941045213385104289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082E0AtanP0 * (q11EdgeS000G023082E0AtanDown ^ 2)) = q11EdgeS000G023082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E0AtanDown ^ 2) 0 q11EdgeS000G023082E0AtanP0 q11EdgeS000G023082E0AtanP1 q11EdgeS000G023082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dfd14a02248bdecc : q11EdgeS000G023082E0AtanP2 = N3.frac (7910509523649413371328486742427406195521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanP2_exact : (q11EdgeS000G023082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G023082E0AtanP2 = N3.frac (7910509523649413371328486742427406195521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dfd14a02248bdecc
  have hBridge2 : q11EdgeS000G023082E0AtanP1 = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4dad9521305f50ca
  have hBridge3 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge10 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88941045213385104289 : Int) * (88941045213385104289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7910509523649413371328486742427406195521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E0AtanP1 * (q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (7910509523649413371328486742427406195521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7910509523649413371328486742427406195521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7910509523649413371328486742427406195521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082E0AtanP1 * (q11EdgeS000G023082E0AtanDown ^ 2)) = q11EdgeS000G023082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E0AtanDown ^ 2) 1 q11EdgeS000G023082E0AtanP1 q11EdgeS000G023082E0AtanP2 q11EdgeS000G023082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0b4a711c1ec9b904 : q11EdgeS000G023082E0AtanP3 = N3.frac (703568985203815938565986433254739569678538011488013309689569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanP3_exact : (q11EdgeS000G023082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G023082E0AtanP3 = N3.frac (703568985203815938565986433254739569678538011488013309689569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0b4a711c1ec9b904
  have hBridge2 : q11EdgeS000G023082E0AtanP2 = N3.frac (7910509523649413371328486742427406195521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dfd14a02248bdecc
  have hBridge3 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge10 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7910509523649413371328486742427406195521 : Int) * (88941045213385104289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (703568985203815938565986433254739569678538011488013309689569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E0AtanP2 * (q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (703568985203815938565986433254739569678538011488013309689569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (703568985203815938565986433254739569678538011488013309689569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (703568985203815938565986433254739569678538011488013309689569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082E0AtanP2 * (q11EdgeS000G023082E0AtanDown ^ 2)) = q11EdgeS000G023082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E0AtanDown ^ 2) 2 q11EdgeS000G023082E0AtanP2 q11EdgeS000G023082E0AtanP3 q11EdgeS000G023082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_853d6ece6d3d8dda : q11EdgeS000G023082E0AtanP4 = N3.frac (62576160923748068845936796801162720698281225593355724524119292621133735280461441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanP4_exact : (q11EdgeS000G023082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G023082E0AtanP4 = N3.frac (62576160923748068845936796801162720698281225593355724524119292621133735280461441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_853d6ece6d3d8dda
  have hBridge2 : q11EdgeS000G023082E0AtanP3 = N3.frac (703568985203815938565986433254739569678538011488013309689569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0b4a711c1ec9b904
  have hBridge3 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge10 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (703568985203815938565986433254739569678538011488013309689569 : Int) * (88941045213385104289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (62576160923748068845936796801162720698281225593355724524119292621133735280461441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E0AtanP3 * (q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (62576160923748068845936796801162720698281225593355724524119292621133735280461441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62576160923748068845936796801162720698281225593355724524119292621133735280461441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (62576160923748068845936796801162720698281225593355724524119292621133735280461441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082E0AtanP3 * (q11EdgeS000G023082E0AtanDown ^ 2)) = q11EdgeS000G023082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E0AtanDown ^ 2) 3 q11EdgeS000G023082E0AtanP3 q11EdgeS000G023082E0AtanP4 q11EdgeS000G023082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d170f24e0208ac82 : q11EdgeS000G023082E0AtanP5 = N3.frac (5565589157999139184608790958900644853266970660815521422196244773438773652435138912983228251828220449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanP5_exact : (q11EdgeS000G023082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G023082E0AtanP5 = N3.frac (5565589157999139184608790958900644853266970660815521422196244773438773652435138912983228251828220449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d170f24e0208ac82
  have hBridge2 : q11EdgeS000G023082E0AtanP4 = N3.frac (62576160923748068845936796801162720698281225593355724524119292621133735280461441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_853d6ece6d3d8dda
  have hBridge3 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge10 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62576160923748068845936796801162720698281225593355724524119292621133735280461441 : Int) * (88941045213385104289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5565589157999139184608790958900644853266970660815521422196244773438773652435138912983228251828220449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E0AtanP4 * (q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (5565589157999139184608790958900644853266970660815521422196244773438773652435138912983228251828220449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5565589157999139184608790958900644853266970660815521422196244773438773652435138912983228251828220449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5565589157999139184608790958900644853266970660815521422196244773438773652435138912983228251828220449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082E0AtanP4 * (q11EdgeS000G023082E0AtanDown ^ 2)) = q11EdgeS000G023082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E0AtanDown ^ 2) 4 q11EdgeS000G023082E0AtanP4 q11EdgeS000G023082E0AtanP5 q11EdgeS000G023082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8d8af9603120cd46 : q11EdgeS000G023082E0AtanP6 = N3.frac (495009316940727371088927797551148686854650449360996664327243489690692062570451942622029943946253343848685180423147405761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanP6_exact : (q11EdgeS000G023082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G023082E0AtanP6 = N3.frac (495009316940727371088927797551148686854650449360996664327243489690692062570451942622029943946253343848685180423147405761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8d8af9603120cd46
  have hBridge2 : q11EdgeS000G023082E0AtanP5 = N3.frac (5565589157999139184608790958900644853266970660815521422196244773438773652435138912983228251828220449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d170f24e0208ac82
  have hBridge3 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9430856017 : Int) * (9430856017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (88941045213385104289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082E0AtanDown ^ 2) = (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanDown) := pow_two q11EdgeS000G023082E0AtanDown
  have hBridge10 : (q11EdgeS000G023082E0AtanDown ^ 2) = N3.frac (88941045213385104289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5565589157999139184608790958900644853266970660815521422196244773438773652435138912983228251828220449 : Int) * (88941045213385104289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (495009316940727371088927797551148686854650449360996664327243489690692062570451942622029943946253343848685180423147405761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082E0AtanP5 * (q11EdgeS000G023082E0AtanDown ^ 2)) = N3.frac (495009316940727371088927797551148686854650449360996664327243489690692062570451942622029943946253343848685180423147405761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (495009316940727371088927797551148686854650449360996664327243489690692062570451942622029943946253343848685180423147405761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (495009316940727371088927797551148686854650449360996664327243489690692062570451942622029943946253343848685180423147405761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082E0AtanP5 * (q11EdgeS000G023082E0AtanDown ^ 2)) = q11EdgeS000G023082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082E0AtanDown ^ 2) 5 q11EdgeS000G023082E0AtanP5 q11EdgeS000G023082E0AtanP6 q11EdgeS000G023082E0AtanP5_exact hBridge19
def q11EdgeS000G023082E0AtanSeries : QI := ⟨((29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773 : Rat) / (4095 * 2 ^ 507)), ((29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS000G023082E0AtanShifted : QI := ⟨((29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773 : Rat) / (4095 * 2 ^ 507)), ((29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS000G023082E0AtanPositive : QI := ⟨((50844400334793310544282078851085131269460408302609909469621198942868358164874578296771052062270003149228587470408458034025648757581186208996898317268061961834059103631361 : Rat) / (78105926513671875 * 2 ^ 507)), ((50844400334823074590205669621683056723805450622982158699564839088348605094061418106215934668722041473505427680390055224273879835251231611490404414640033414701837183715327 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS000G023082E0AtanValue : QI := ⟨((1708248964033 : Rat) / 1099511627776), ((1708248964035 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_32f2a6d3a1d26bed : q11EdgeS000G023082E0AtanSeries.lo = N3.frac (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1b5f33d5cc5c2de : q11EdgeS000G023082E0AtanSeries.hi = N3.frac (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanSeries_exact : atser q11EdgeS000G023082E0AtanRatio = q11EdgeS000G023082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082E0AtanRatio q11EdgeS000G023082E0AtanDown q11EdgeS000G023082E0AtanUp q11EdgeS000G023082E0AtanH0 q11EdgeS000G023082E0AtanP6 q11EdgeS000G023082E0AtanSeries
    q11EdgeS000G023082E0AtanDown_exact q11EdgeS000G023082E0AtanUp_exact q11EdgeS000G023082E0AtanH0_exact q11EdgeS000G023082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E0AtanDown = N3.frac (9430856017) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G023082E0AtanUp = N3.frac (18861712035) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082E0AtanH0 = N3.frac (794266538453792706504039669686151044576258724015964937071172246734672315716907386430929639811932561312731524157866797647) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_269387d3ce92738e
  have hBridge7 : q11EdgeS000G023082E0AtanP6 = N3.frac (495009316940727371088927797551148686854650449360996664327243489690692062570451942622029943946253343848685180423147405761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8d8af9603120cd46
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9430856017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9430856017 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (9430856017 : Int) * (794266538453792706504039669686151044576258724015964937071172246734672315716907386430929639811932561312731524157866797647 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (7490613363278712822604337553666330080312844802734705330838691140361093011202119693953876948524006944254395513309798946473731391999 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanH0) = N3.frac (7490613363278712822604337553666330080312844802734705330838691140361093011202119693953876948524006944254395513309798946473731391999) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9430856017 : Int) * (495009316940727371088927797551148686854650449360996664327243489690692062570451942622029943946253343848685180423147405761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4668361595141518759990606561613808458684828994787909196887513521773540707186687189486309853619696072441742571332370317699067313937 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanP6) = N3.frac (4668361595141518759990606561613808458684828994787909196887513521773540707186687189486309853619696072441742571332370317699067313937) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4668361595141518759990606561613808458684828994787909196887513521773540707186687189486309853619696072441742571332370317699067313937 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4668361595141518759990606561613808458684828994787909196887513521773540707186687189486309853619696072441742571332370317699067313937 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanP6) / (13 : Rat)) = N3.frac (4668361595141518759990606561613808458684828994787909196887513521773540707186687189486309853619696072441742571332370317699067313937) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((7490613363278712822604337553666330080312844802734705330838691140361093011202119693953876948524006944254395513309798946473731391999 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4668361595141518759990606561613808458684828994787909196887513521773540707186687189486309853619696072441742571332370317699067313937 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanH0) - ((q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanP6) / (13 : Rat))) = N3.frac (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((7490613363278712822604337553666330080312844802734705330838691140361093011202119693953876948524006944254395513309798946473731391999 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4668361595141518759990606561613808458684828994787909196887513521773540707186687189486309853619696072441742571332370317699067313937 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (29430686673758538785006817499656142033213970365814949629382527515956848132673491120125215866210167944150296343291560939821145175748684380446885490686319083 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanH0) + ((q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanP6) / (13 : Rat))) = N3.frac (29430686673758538785006817499656142033213970365814949629382527515956848132673491120125215866210167944150296343291560939821145175748684380446885490686319083) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18861712035 : Int) * 549755813888 - (9430856017 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G023082E0AtanUp - q11EdgeS000G023082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((29430686673758538785006817499656142033213970365814949629382527515956848132673491120125215866210167944150296343291560939821145175748684380446885490686319083 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanH0) + ((q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G023082E0AtanUp - q11EdgeS000G023082E0AtanDown)) = N3.frac (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082E0AtanSeries.lo = N3.frac (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32f2a6d3a1d26bed
  have hBridge52 : q11EdgeS000G023082E0AtanSeries.hi = N3.frac (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1b5f33d5cc5c2de
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanH0) - ((q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanP6) / (13 : Rat))) = q11EdgeS000G023082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanH0) + ((q11EdgeS000G023082E0AtanDown * q11EdgeS000G023082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G023082E0AtanUp - q11EdgeS000G023082E0AtanDown)) = q11EdgeS000G023082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a71ab378eb38b272 : q11EdgeS000G023082E0AtanShifted.lo = N3.frac (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04ee7eb8c77f23c9 : q11EdgeS000G023082E0AtanShifted.hi = N3.frac (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanShifted_exact : atanS q11EdgeS000G023082E0AtanReduced = q11EdgeS000G023082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082E0AtanReduced q11EdgeS000G023082E0AtanRatio q11EdgeS000G023082E0AtanIndex q11EdgeS000G023082E0AtanSeries q11EdgeS000G023082E0AtanShifted
    q11EdgeS000G023082E0AtanIndex_exact q11EdgeS000G023082E0AtanRatio_exact q11EdgeS000G023082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E0AtanSeries.lo = N3.frac (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32f2a6d3a1d26bed
  have hBridge5 : q11EdgeS000G023082E0AtanSeries.hi = N3.frac (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1b5f33d5cc5c2de
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082E0AtanSeries.lo) = N3.frac (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082E0AtanSeries.hi) = N3.frac (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082E0AtanShifted.lo = N3.frac (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a71ab378eb38b272
  have hBridge17 : q11EdgeS000G023082E0AtanShifted.hi = N3.frac (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04ee7eb8c77f23c9
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082E0AtanSeries.lo) = q11EdgeS000G023082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082E0AtanSeries.hi) = q11EdgeS000G023082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fc73a13542522d10 : q11EdgeS000G023082E0AtanPositive.lo = N3.frac (50844400334793310544282078851085131269460408302609909469621198942868358164874578296771052062270003149228587470408458034025648757581186208996898317268061961834059103631361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ad19cf039592383 : q11EdgeS000G023082E0AtanPositive.hi = N3.frac (50844400334823074590205669621683056723805450622982158699564839088348605094061418106215934668722041473505427680390055224273879835251231611490404414640033414701837183715327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082E0AtanPositive_exact : atanP q11EdgeS000G023082E0AtanMagnitude = q11EdgeS000G023082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082E0AtanMagnitude q11EdgeS000G023082E0AtanReduced q11EdgeS000G023082E0AtanShifted q11EdgeS000G023082E0AtanPositive
    q11EdgeS000G023082E0AtanReduced_exact q11EdgeS000G023082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E0AtanMagnitude = N3.frac (3007938991609330972481) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (1 : Int) * 51600071925000000000 < (3007938991609330972481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2956338919684330972480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082E0AtanShifted.lo = N3.frac (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a71ab378eb38b272
  have hBridge24 : q11EdgeS000G023082E0AtanShifted.hi = N3.frac (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04ee7eb8c77f23c9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (29430686675319031987343730120201508324229963532567941498793301058775237750552628970524012279099896153628445711199213684320920581114511951297310970218699243 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50844400334793310544282078851085131269460408302609909469621198942868358164874578296771052062270003149228587470408458034025648757581186208996898317268061961834059103631361 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082E0AtanShifted.hi) = N3.frac (50844400334793310544282078851085131269460408302609909469621198942868358164874578296771052062270003149228587470408458034025648757581186208996898317268061961834059103631361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (29430686673758538785003876431851202876395176283681132930053556073690131749879451986606498535564640331220919968083780531295506877928744987146735078278538773 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50844400334823074590205669621683056723805450622982158699564839088348605094061418106215934668722041473505427680390055224273879835251231611490404414640033414701837183715327 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082E0AtanShifted.lo) = N3.frac (50844400334823074590205669621683056723805450622982158699564839088348605094061418106215934668722041473505427680390055224273879835251231611490404414640033414701837183715327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082E0AtanPositive.lo = N3.frac (50844400334793310544282078851085131269460408302609909469621198942868358164874578296771052062270003149228587470408458034025648757581186208996898317268061961834059103631361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc73a13542522d10
  have hBridge46 : q11EdgeS000G023082E0AtanPositive.hi = N3.frac (50844400334823074590205669621683056723805450622982158699564839088348605094061418106215934668722041473505427680390055224273879835251231611490404414640033414701837183715327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ad19cf039592383
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (50844400334793310544282078851085131269460408302609909469621198942868358164874578296771052062270003149228587470408458034025648757581186208996898317268061961834059103631361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50844400334793310544282078851085131269460408302609909469621198942868358164874578296771052062270003149228587470408458034025648757581186208996898317268061961834059103631361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082E0AtanShifted.hi) = q11EdgeS000G023082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (50844400334823074590205669621683056723805450622982158699564839088348605094061418106215934668722041473505427680390055224273879835251231611490404414640033414701837183715327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50844400334823074590205669621683056723805450622982158699564839088348605094061418106215934668722041473505427680390055224273879835251231611490404414640033414701837183715327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082E0AtanShifted.lo) = q11EdgeS000G023082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082E0AtanValue_exact : atanI q11EdgeS000G023082E0AtanArgument = q11EdgeS000G023082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082E0AtanArgument q11EdgeS000G023082E0AtanMagnitude q11EdgeS000G023082E0AtanPositive q11EdgeS000G023082E0AtanValue
    q11EdgeS000G023082E0AtanMagnitude_exact q11EdgeS000G023082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E0AtanArgument = N3.frac (3007938991609330972481) (51600071925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51600071925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51600071924999999999 rfl
  have hInt7 : (0 : Int) * 51600071925000000000 ≤ (3007938991609330972481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007938991609330972481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082E0AtanPositive.lo = N3.frac (50844400334793310544282078851085131269460408302609909469621198942868358164874578296771052062270003149228587470408458034025648757581186208996898317268061961834059103631361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc73a13542522d10
  have hBridge10 : q11EdgeS000G023082E0AtanPositive.hi = N3.frac (50844400334823074590205669621683056723805450622982158699564839088348605094061418106215934668722041473505427680390055224273879835251231611490404414640033414701837183715327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ad19cf039592383
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1708248964033 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (50844400334793310544282078851085131269460408302609909469621198942868358164874578296771052062270003149228587470408458034025648757581186208996898317268061961834059103631361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5072616041554799465483902069096589382616244859891788440280424935772019790612112958698224762102777938714601601920795599684476459830296395875231037768711431109205752283136 rfl
  have hInt13 : (50844400334793310544282078851085131269460408302609909469621198942868358164874578296771052062270003149228587470408458034025648757581186208996898317268061961834059103631361 : Int) * 1099511627776 < ((1708248964033 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27653298361117810294535658010271131633807459189293637128406289303372677221783253990146968177532421093348096082411134309453083758810818556647670135274488568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS000G023082E0AtanPositive.lo) = N3.frac (1708248964033) 1099511627776 := root129_rdn_cert (1708248964033 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1708248964035 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (50844400334823074590205669621683056723805450622982158699564839088348605094061418106215934668722041473505427680390055224273879835251231611490404414640033414701837183715327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5072616221529095204479559105350721994292377884400659967361461061274965698317279583163289821231496241367473571769371404129222172649159834189817765579851564562749170122751 rfl
  have hInt17 : (50844400334823074590205669621683056723805450622982158699564839088348605094061418106215934668722041473505427680390055224273879835251231611490404414640033414701837183715327 : Int) * 1099511627776 ≤ (1708248964035 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27653298181143514555540000974016999022131326164784765601325253177869731314078087365681903118403702790695224112562558505008338045991955118333083407463348435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS000G023082E0AtanPositive.hi) = N3.frac (1708248964035) 1099511627776 := root129_rup_cert (1708248964035 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082E0AtanValue.lo = N3.frac (1708248964033) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G023082E0AtanValue.hi = N3.frac (1708248964035) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708248964033 : Int) * 1099511627776 = (1708248964033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082E0AtanPositive.lo) = q11EdgeS000G023082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708248964035 : Int) * 1099511627776 = (1708248964035 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082E0AtanPositive.hi) = q11EdgeS000G023082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082E0 : EV := ⟨⟨((-126182745107 : Rat) / 549755813888), ((-126182744979 : Rat) / 549755813888)⟩, ⟨((1930596841733 : Rat) / 2199023255552), ((1930596841945 : Rat) / 2199023255552)⟩, ⟨((1708248964033 : Rat) / 1099511627776), ((1708248964035 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G023082E0AtU_exact : edge q11EdgeS000G023082E0U q11EdgeS000G023082Y = q11EdgeS000G023082E0 := by
  refine q11Edge082_exact q11EdgeS000G023082E0U q11EdgeS000G023082Y q11EdgeS000G023082E0LogArgument q11EdgeS000G023082E0AtanArgument q11EdgeS000G023082E0LogValue q11EdgeS000G023082E0AtanValue q11EdgeS000G023082E0
    q11EdgeS000G023082E0LogArgument_exact q11EdgeS000G023082E0AtanArgument_exact q11EdgeS000G023082E0LogValue_exact q11EdgeS000G023082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082E0U = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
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
  have hInt18 : (0 : Int) * 1250406181029753845000 ≤ (3007938991609330972481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007938991609330972481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082E0LogValue.lo = N3.frac (1930596841733) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G023082E0LogValue.hi = N3.frac (1930596841945) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930596841733 : Int) * (2199023255552 : Int) = (1930596841733 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.lo) = N3.frac (1930596841733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930596841945 : Int) * (2199023255552 : Int) = (1930596841945 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.hi) = N3.frac (1930596841945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082E0AtanValue.lo = N3.frac (1708248964033) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G023082E0AtanValue.hi = N3.frac (1708248964035) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930596841733 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268426413819 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268426413819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007938991609330972481 : Int) * (-268426413819 : Int) * (2749672270970392764009089597440000 : Int) = (-807410276504031844400918607114939 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.lo) - (1 : Rat))) = N3.frac (-807410276504031844400918607114939) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (1708248964033 : Int) * (4296362923391238693764202496 : Int) = (275455529405967306479765625 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082E0AtanValue.lo) = N3.frac (275455529405967306479765625) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-807410276504031844400918607114939 : Int) * 4296362923391238693764202496 + (275455529405967306479765625 : Int) * 2749672270970392764009089597440000) * (2749672270970392764009089597440000 : Int) = (-631118737684212768253868607114939 : Int) * 2749672270970392764009089597440000 * 4296362923391238693764202496 := rfl
  have hBridge57 : ((q11EdgeS000G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082E0AtanValue.lo)) = N3.frac (-631118737684212768253868607114939) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930596841945 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268426413607 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268426413607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007938991609330972481 : Int) * (-268426413607 : Int) * (2749672270970392764009089597440000 : Int) = (-807410275866348778179740440948967 : Int) * 1250406181029753845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.hi) - (1 : Rat))) = N3.frac (-807410275866348778179740440948967) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (1708248964035 : Int) * (4296362923391238693764202496 : Int) = (275455529406289806929296875 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082E0AtanValue.hi) = N3.frac (275455529406289806929296875) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749672270970392764009089597440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-807410275866348778179740440948967 : Int) * 4296362923391238693764202496 + (275455529406289806929296875 : Int) * 2749672270970392764009089597440000) * (2749672270970392764009089597440000 : Int) = (-631118737046323301744990440948967 : Int) * 2749672270970392764009089597440000 * 4296362923391238693764202496 := rfl
  have hBridge77 : ((q11EdgeS000G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082E0AtanValue.hi)) = N3.frac (-631118737046323301744990440948967) (2749672270970392764009089597440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749672270970392764009089597440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-252365490214 : Int) * 2749672270970392764009089597440000 ≤ (-631118737684212768253868607114939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182677889338182791621124435214336 rfl
  have hInt80 : (-631118737684212768253868607114939 : Int) * 1099511627776 < ((-252365490214 : Int)+1) * 2749672270970392764009089597440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2566994381632209972387965162225663 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082E0AtanValue.lo))) = N3.frac (-252365490214) 1099511627776 := root129_rdn_cert (-252365490214 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749672270970392764009089597440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-252365489958 : Int)-1) * 2749672270970392764009089597440000 < (-631118737046323301744990440948967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383134454228896406116959789252607 rfl
  have hInt84 : (-631118737046323301744990440948967 : Int) * 1099511627776 ≤ (-252365489958 : Int) * 2749672270970392764009089597440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2366537816741496357892129808187392 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082E0AtanValue.hi))) = N3.frac (-252365489958) 1099511627776 := root129_rup_cert (-252365489958 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082E0.g.lo = N3.frac (-126182745107) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-252365490214 : Int) * 549755813888 = (-126182745107 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082E0AtanValue.lo))) = q11EdgeS000G023082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082E0.g.hi = N3.frac (-126182744979) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-252365489958 : Int) * 549755813888 = (-126182744979 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082E0AtanValue.hi))) = q11EdgeS000G023082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082E0.l.lo = N3.frac (1930596841733) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930596841733 : Int) * 2199023255552 = (1930596841733 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.lo) = q11EdgeS000G023082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082E0.l.hi = N3.frac (1930596841945) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930596841945 : Int) * 2199023255552 = (1930596841945 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082E0LogValue.hi) = q11EdgeS000G023082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082E0.a.lo = N3.frac (1708248964033) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1708248964033 : Int) * 1099511627776 = (1708248964033 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G023082E0AtanValue.lo = q11EdgeS000G023082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082E0.a.hi = N3.frac (1708248964035) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1708248964035 : Int) * 1099511627776 = (1708248964035 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G023082E0AtanValue.hi = q11EdgeS000G023082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082E0_exact : edge (q11EdgeS000G023082X) q11EdgeS000G023082Y = q11EdgeS000G023082E0 := by
  rw [q11EdgeS000G023082E0U_exact]
  exact q11EdgeS000G023082E0AtU_exact

end Li2Lean.P0.Q11Data
end
