/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G003.Coordinates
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
def q11EdgeS004G003082F01U : Rat := ((801464334796862146709 : Rat) / 214953574453150205000)
def q11EdgeS004G003082F01LogArgument : Rat := ((658028687909329734046967234469675839530681 : Rat) / 46205039170185988452510448291542025000000)
def q11EdgeS004G003082F01AtanArgument : Rat := ((801464334796862146709 : Rat) / 125234212410000000000)
theorem q11EdgeS004G003082F01U_exact : q11EdgeS004G003082X + frequencyEdge 1 = q11EdgeS004G003082F01U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 2 + (3 : Int) * 214953574453150205000) * (214953574453150205000 : Int) = (801464334796862146709 : Int) * 214953574453150205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G003082X + frequencyEdge 1) = N3.frac (801464334796862146709) (214953574453150205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082F01U = N3.frac (801464334796862146709) (214953574453150205000) := rfl
  have hInt9 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (801464334796862146709 : Int) * 214953574453150205000 = (801464334796862146709 : Int) * 214953574453150205000 := rfl
  have hBridge12 : (q11EdgeS004G003082X + frequencyEdge 1) = q11EdgeS004G003082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082F01LogArgument_exact : q11EdgeS004G003082F01U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082F01LogArgument := by
  have hBridge1 : q11EdgeS004G003082F01U = N3.frac (801464334796862146709) (214953574453150205000) := rfl
  have hInt2 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (801464334796862146709 : Int) * (801464334796862146709 : Int) * (46205039170185988452510448291542025000000 : Int) = (642345079951376736038867234469675839530681 : Int) * 214953574453150205000 * 214953574453150205000 := rfl
  have hBridge6 : (q11EdgeS004G003082F01U * q11EdgeS004G003082F01U) = N3.frac (642345079951376736038867234469675839530681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01U ^ 2) = (q11EdgeS004G003082F01U * q11EdgeS004G003082F01U) := pow_two q11EdgeS004G003082F01U
  have hBridge8 : (q11EdgeS004G003082F01U ^ 2) = N3.frac (642345079951376736038867234469675839530681) (46205039170185988452510448291542025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt10 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25046842482000000 : Int) * (25046842482000000 : Int) * (1848201566807439538100417931661681 : Int) = (627344318318119920324000000000000 : Int) * 42990714890630041 * 42990714890630041 := rfl
  have hBridge14 : (q11EdgeS004G003082Y * q11EdgeS004G003082Y) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G003082Y ^ 2) = (q11EdgeS004G003082Y * q11EdgeS004G003082Y) := pow_two q11EdgeS004G003082Y
  have hBridge16 : (q11EdgeS004G003082Y ^ 2) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := hBridge15.trans hBridge14
  have hInt17 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((642345079951376736038867234469675839530681 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 46205039170185988452510448291542025000000) * (46205039170185988452510448291542025000000 : Int) = (658028687909329734046967234469675839530681 : Int) * 46205039170185988452510448291542025000000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082F01U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (658028687909329734046967234469675839530681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082F01LogArgument = N3.frac (658028687909329734046967234469675839530681) (46205039170185988452510448291542025000000) := rfl
  have hInt23 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (658028687909329734046967234469675839530681 : Int) * 46205039170185988452510448291542025000000 = (658028687909329734046967234469675839530681 : Int) * 46205039170185988452510448291542025000000 := rfl
  have hBridge26 : ((q11EdgeS004G003082F01U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082F01AtanArgument_exact : q11EdgeS004G003082F01U / q11EdgeS004G003082Y = q11EdgeS004G003082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G003082F01U = N3.frac (801464334796862146709) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (801464334796862146709 : Int) * 42990714890630041 * (125234212410000000000 : Int) = (801464334796862146709 : Int) * 214953574453150205000 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082F01U / q11EdgeS004G003082Y) = N3.frac (801464334796862146709) (125234212410000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082F01AtanArgument = N3.frac (801464334796862146709) (125234212410000000000) := rfl
  have hInt10 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (801464334796862146709 : Int) * 125234212410000000000 = (801464334796862146709 : Int) * 125234212410000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082F01U / q11EdgeS004G003082Y) = q11EdgeS004G003082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082F01LogK : Int := 4
def q11EdgeS004G003082F01LogDown : Rat := ((489333933295 : Rat) / 549755813888)
def q11EdgeS004G003082F01LogUp : Rat := ((978667866591 : Rat) / 1099511627776)
def q11EdgeS004G003082F01LogY : Rat := ((-60421880593 : Rat) / 1039089747183)
theorem q11EdgeS004G003082F01LogK_exact : logRed q11EdgeS004G003082F01LogArgument = q11EdgeS004G003082F01LogK := by
  have hBridge1 : q11EdgeS004G003082F01LogArgument = N3.frac (658028687909329734046967234469675839530681) (46205039170185988452510448291542025000000) := rfl
  have hInt2 : (46205039170185988452510448291542025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8605095631018867930600617256586732740279 : Int) * 658028687909329734046967234469675839530681 + (122549399137125732797015154678424567998497 : Int) * 46205039170185988452510448291542025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082F01LogArgument.num = (658028687909329734046967234469675839530681 : Int) ∧ q11EdgeS004G003082F01LogArgument.den = (46205039170185988452510448291542025000000 : Nat) := N3.canonical hInt2 (-8605095631018867930600617256586732740279) (122549399137125732797015154678424567998497) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 658028687909329734046967234469675839530681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (658028687909329734046967234469675839530681 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 658028687909329734046967234469675839530681 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46205039170185988452510448291542025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46205039170185988452510448291542025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46205039170185988452510448291542025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369640313361487907620083586332336200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (658028687909329734046967234469675839530681 : Int) * 1 * (369640313361487907620083586332336200000000 : Int) = (658028687909329734046967234469675839530681 : Int) * 46205039170185988452510448291542025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082F01LogArgument / pow2z (3 : Int)) = N3.frac (658028687909329734046967234469675839530681) (369640313361487907620083586332336200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (369640313361487907620083586332336200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369640313361487907620083586332336199999999 rfl
  have hInt41 : (4 : Int) * 369640313361487907620083586332336200000000 < (658028687909329734046967234469675839530681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495524810282037571660567358079682718592042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G003082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G003082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 658028687909329734046967234469675839530681 : Int) - (Nat.log2 46205039170185988452510448291542025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G003082F01LogArgument (3) he hBridge42
theorem q11EdgeS004G003082F01LogDown_exact : rdn (q11EdgeS004G003082F01LogArgument / pow2z q11EdgeS004G003082F01LogK) = q11EdgeS004G003082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G003082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G003082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F01LogArgument = N3.frac (658028687909329734046967234469675839530681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (739280626722975815240167172664672400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (658028687909329734046967234469675839530681 : Int) * 1 * (739280626722975815240167172664672400000000 : Int) = (658028687909329734046967234469675839530681 : Int) * 46205039170185988452510448291542025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F01LogArgument / pow2z q11EdgeS004G003082F01LogK) = N3.frac (658028687909329734046967234469675839530681) (739280626722975815240167172664672400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (739280626722975815240167172664672400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (978667866590 : Int) * 739280626722975815240167172664672400000000 ≤ (658028687909329734046967234469675839530681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199742141837696661203235264183318203795456 rfl
  have hInt18 : (658028687909329734046967234469675839530681 : Int) * 1099511627776 < ((978667866590 : Int)+1) * 739280626722975815240167172664672400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539538484885279154036931908481354196204543 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082F01LogArgument / pow2z q11EdgeS004G003082F01LogK)) = N3.frac (978667866590) 1099511627776 := root129_rdn_cert (978667866590 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082F01LogDown = N3.frac (489333933295) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (978667866590 : Int) * 549755813888 = (489333933295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082F01LogArgument / pow2z q11EdgeS004G003082F01LogK)) = q11EdgeS004G003082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082F01LogUp_exact : rup (q11EdgeS004G003082F01LogArgument / pow2z q11EdgeS004G003082F01LogK) = q11EdgeS004G003082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G003082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G003082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F01LogArgument = N3.frac (658028687909329734046967234469675839530681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (739280626722975815240167172664672400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (658028687909329734046967234469675839530681 : Int) * 1 * (739280626722975815240167172664672400000000 : Int) = (658028687909329734046967234469675839530681 : Int) * 46205039170185988452510448291542025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F01LogArgument / pow2z q11EdgeS004G003082F01LogK) = N3.frac (658028687909329734046967234469675839530681) (739280626722975815240167172664672400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (739280626722975815240167172664672400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((978667866591 : Int)-1) * 739280626722975815240167172664672400000000 < (658028687909329734046967234469675839530681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199742141837696661203235264183318203795455 rfl
  have hInt18 : (658028687909329734046967234469675839530681 : Int) * 1099511627776 ≤ (978667866591 : Int) * 739280626722975815240167172664672400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 539538484885279154036931908481354196204544 rfl
  have hBridge19 : (rup (q11EdgeS004G003082F01LogArgument / pow2z q11EdgeS004G003082F01LogK)) = N3.frac (978667866591) 1099511627776 := root129_rup_cert (978667866591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082F01LogUp = N3.frac (978667866591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (978667866591 : Int) * 1099511627776 = (978667866591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082F01LogArgument / pow2z q11EdgeS004G003082F01LogK)) = q11EdgeS004G003082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082F01LogY_exact : logCoordinate q11EdgeS004G003082F01LogDown = q11EdgeS004G003082F01LogY := by
  have hBridge1 : q11EdgeS004G003082F01LogDown = N3.frac (489333933295) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((489333933295 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-60421880593 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082F01LogDown - (1 : Rat)) = N3.frac (-60421880593) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((489333933295 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1039089747183 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082F01LogDown + (1 : Rat)) = N3.frac (1039089747183) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-60421880593 : Int) * 549755813888 * (1039089747183 : Int) = (-60421880593 : Int) * 549755813888 * (1039089747183 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082F01LogDown - (1 : Rat)) / (q11EdgeS004G003082F01LogDown + (1 : Rat))) = N3.frac (-60421880593) (1039089747183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082F01LogDown = ((q11EdgeS004G003082F01LogDown - (1 : Rat)) / (q11EdgeS004G003082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082F01LogDown = N3.frac (-60421880593) (1039089747183) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt23 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-60421880593 : Int) * 1039089747183 = (-60421880593 : Int) * 1039089747183 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082F01LogDown = q11EdgeS004G003082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082F01LogH0 : Rat := ((62840412424089544543837753886242180616717917564062127132716192397797837339175347917406334131372859330813956773847024558892 : Rat) / 62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985)
def q11EdgeS004G003082F01LogH1 : Rat := ((19417967246140958233523551672145720282353237387548847644537946163377420607195666899386536364189043 : Rat) / 58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865)
def q11EdgeS004G003082F01LogH2 : Rat := ((10794859128605004631614991437355403458081544202992326246482815878232079712 : Rat) / 53843908521088741258425152426134992561104642217093982162171273732726837785)
def q11EdgeS004G003082F01LogH3 : Rat := ((1428585421506577095597255888999478335512550193919 : Rat) / 9973795381879086630899768570966376499831670835813)
def q11EdgeS004G003082F01LogH4 : Rat := ((147032589661712249025620 : Rat) / 1319642503301015491198931)
def q11EdgeS004G003082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082F01LogP1 : Rat := ((3650803654394750031649 : Rat) / 1079707502700830856435489)
def q11EdgeS004G003082F01LogP2 : Rat := ((13328367322942061432077397278378886501659201 : Rat) / 1165768291388464671144128794009056993486818669121)
def q11EdgeS004G003082F01LogP3 : Rat := ((48659252129712449329081510948821148876166299983463802485762052449 : Rat) / 1258688770622853691755393173597960865064783844035963219375432372972835169)
def q11EdgeS004G003082F01LogP4 : Rat := ((177645375495269733298121288661721492572733810029396977392013948263249303722125947958401 : Rat) / 1359015709206780272738040878478774949750936763108882781792618336867209815941988842910741678912641)
def q11EdgeS004G003082F01LogP5 : Rat := ((648548386044458319639442888250626762866325678472574522422876723184319955498460322682630642255396921685433249 : Rat) / 1467339457518851273133540109009869847837447964649406804923672267735195793348633131033218129760399091970361324258683116449)
def q11EdgeS004G003082F01LogP6 : Rat := ((2367722817822925535707335850548433292068236185407272684782133464897803455677532051917326515028109081522426675598673795465026897601 : Rat) / 1584297421292070794719056670418150005747063690407702943211523372527131217647084454406168970406285682029611784091192243143312037071790002043258561)
theorem q11EdgeS004G003082F01LogH6_exact : hsum (q11EdgeS004G003082F01LogY ^ 2) 6 0 = q11EdgeS004G003082F01LogH6 := by
  have hBridge1 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt2 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge6 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge8 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082F01LogH5_exact : hsum (q11EdgeS004G003082F01LogY ^ 2) 5 1 = q11EdgeS004G003082F01LogH5 := by
  have hBridge1 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt2 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge6 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge8 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3650803654394750031649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1079707502700830856435489 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH6)) = q11EdgeS004G003082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F01LogY ^ 2) 5 0 q11EdgeS004G003082F01LogH6 q11EdgeS004G003082F01LogH5 q11EdgeS004G003082F01LogH6_exact hBridge32
theorem q11EdgeS004G003082F01LogH4_exact : hsum (q11EdgeS004G003082F01LogY ^ 2) 4 2 = q11EdgeS004G003082F01LogH4 := by
  have hBridge1 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt2 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge6 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge8 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F01LogH4 = N3.frac (147032589661712249025620) (1319642503301015491198931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11876782529709139420790379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3650803654394750031649 : Int) * (1 : Int) * (11876782529709139420790379 : Int) = (3650803654394750031649 : Int) * 1079707502700830856435489 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH5) = N3.frac (3650803654394750031649) (11876782529709139420790379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11876782529709139420790379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1319642503301015491198931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11876782529709139420790379 + (3650803654394750031649 : Int) * 9) * (1319642503301015491198931 : Int) = (147032589661712249025620 : Int) * 9 * 11876782529709139420790379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH5)) = N3.frac (147032589661712249025620) (1319642503301015491198931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1319642503301015491198931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1319642503301015491198931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147032589661712249025620 : Int) * 1319642503301015491198931 = (147032589661712249025620 : Int) * 1319642503301015491198931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH5)) = q11EdgeS004G003082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F01LogY ^ 2) 4 1 q11EdgeS004G003082F01LogH5 q11EdgeS004G003082F01LogH4 q11EdgeS004G003082F01LogH5_exact hBridge32
theorem q11EdgeS004G003082F01LogH3_exact : hsum (q11EdgeS004G003082F01LogY ^ 2) 3 3 = q11EdgeS004G003082F01LogH3 := by
  have hBridge1 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt2 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge6 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge8 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F01LogH3 = N3.frac (1428585421506577095597255888999478335512550193919) (9973795381879086630899768570966376499831670835813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F01LogH4 = N3.frac (147032589661712249025620) (1319642503301015491198931) := rfl
  have hInt19 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1319642503301015491198931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1424827911697012375842824081566625214261667262259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3650803654394750031649 : Int) * (147032589661712249025620 : Int) * (1424827911697012375842824081566625214261667262259 : Int) = (536787115652102822061686776121874464411847380 : Int) * 1079707502700830856435489 * 1319642503301015491198931 := rfl
  have hBridge23 : ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH4) = N3.frac (536787115652102822061686776121874464411847380) (1424827911697012375842824081566625214261667262259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1424827911697012375842824081566625214261667262259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9973795381879086630899768570966376499831670835813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1424827911697012375842824081566625214261667262259 + (536787115652102822061686776121874464411847380 : Int) * 7) * (9973795381879086630899768570966376499831670835813 : Int) = (1428585421506577095597255888999478335512550193919 : Int) * 7 * 1424827911697012375842824081566625214261667262259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH4)) = N3.frac (1428585421506577095597255888999478335512550193919) (9973795381879086630899768570966376499831670835813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9973795381879086630899768570966376499831670835813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9973795381879086630899768570966376499831670835813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1428585421506577095597255888999478335512550193919 : Int) * 9973795381879086630899768570966376499831670835813 = (1428585421506577095597255888999478335512550193919 : Int) * 9973795381879086630899768570966376499831670835813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH4)) = q11EdgeS004G003082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F01LogY ^ 2) 3 2 q11EdgeS004G003082F01LogH4 q11EdgeS004G003082F01LogH3 q11EdgeS004G003082F01LogH4_exact hBridge32
theorem q11EdgeS004G003082F01LogH2_exact : hsum (q11EdgeS004G003082F01LogY ^ 2) 2 4 = q11EdgeS004G003082F01LogH2 := by
  have hBridge1 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt2 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge6 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge8 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F01LogH2 = N3.frac (10794859128605004631614991437355403458081544202992326246482815878232079712) (53843908521088741258425152426134992561104642217093982162171273732726837785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F01LogH3 = N3.frac (1428585421506577095597255888999478335512550193919) (9973795381879086630899768570966376499831670835813) := rfl
  have hInt19 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9973795381879086630899768570966376499831670835813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10768781704217748251685030485226998512220928443418796432434254746545367557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3650803654394750031649 : Int) * (1428585421506577095597255888999478335512550193919 : Int) * (10768781704217748251685030485226998512220928443418796432434254746545367557 : Int) = (5215484877451275985992190425680989172123151914705962809712226337342431 : Int) * 1079707502700830856435489 * 9973795381879086630899768570966376499831670835813 := rfl
  have hBridge23 : ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH3) = N3.frac (5215484877451275985992190425680989172123151914705962809712226337342431) (10768781704217748251685030485226998512220928443418796432434254746545367557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10768781704217748251685030485226998512220928443418796432434254746545367557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53843908521088741258425152426134992561104642217093982162171273732726837785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10768781704217748251685030485226998512220928443418796432434254746545367557 + (5215484877451275985992190425680989172123151914705962809712226337342431 : Int) * 5) * (53843908521088741258425152426134992561104642217093982162171273732726837785 : Int) = (10794859128605004631614991437355403458081544202992326246482815878232079712 : Int) * 5 * 10768781704217748251685030485226998512220928443418796432434254746545367557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH3)) = N3.frac (10794859128605004631614991437355403458081544202992326246482815878232079712) (53843908521088741258425152426134992561104642217093982162171273732726837785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53843908521088741258425152426134992561104642217093982162171273732726837785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53843908521088741258425152426134992561104642217093982162171273732726837785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10794859128605004631614991437355403458081544202992326246482815878232079712 : Int) * 53843908521088741258425152426134992561104642217093982162171273732726837785 = (10794859128605004631614991437355403458081544202992326246482815878232079712 : Int) * 53843908521088741258425152426134992561104642217093982162171273732726837785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH3)) = q11EdgeS004G003082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F01LogY ^ 2) 2 3 q11EdgeS004G003082F01LogH3 q11EdgeS004G003082F01LogH2 q11EdgeS004G003082F01LogH3_exact hBridge32
theorem q11EdgeS004G003082F01LogH1_exact : hsum (q11EdgeS004G003082F01LogY ^ 2) 1 5 = q11EdgeS004G003082F01LogH1 := by
  have hBridge1 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt2 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge6 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge8 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F01LogH1 = N3.frac (19417967246140958233523551672145720282353237387548847644537946163377420607195666899386536364189043) (58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F01LogH2 = N3.frac (10794859128605004631614991437355403458081544202992326246482815878232079712) (53843908521088741258425152426134992561104642217093982162171273732726837785) := rfl
  have hInt19 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53843908521088741258425152426134992561104642217093982162171273732726837785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3650803654394750031649 : Int) * (10794859128605004631614991437355403458081544202992326246482815878232079712 : Int) * (58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 : Int) = (39409911155387677814450256800225628497287246922185756013573582122762120615455620844479090805088 : Int) * 1079707502700830856435489 * 53843908521088741258425152426134992561104642217093982162171273732726837785 := rfl
  have hBridge23 : ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH2) = N3.frac (39409911155387677814450256800225628497287246922185756013573582122762120615455620844479090805088) (58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 + (39409911155387677814450256800225628497287246922185756013573582122762120615455620844479090805088 : Int) * 3) * (58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 : Int) = (19417967246140958233523551672145720282353237387548847644537946163377420607195666899386536364189043 : Int) * 3 * 58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH2)) = N3.frac (19417967246140958233523551672145720282353237387548847644537946163377420607195666899386536364189043) (58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19417967246140958233523551672145720282353237387548847644537946163377420607195666899386536364189043 : Int) * 58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 = (19417967246140958233523551672145720282353237387548847644537946163377420607195666899386536364189043 : Int) * 58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH2)) = q11EdgeS004G003082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F01LogY ^ 2) 1 4 q11EdgeS004G003082F01LogH2 q11EdgeS004G003082F01LogH1 q11EdgeS004G003082F01LogH2_exact hBridge32
theorem q11EdgeS004G003082F01LogH0_exact : hsum (q11EdgeS004G003082F01LogY ^ 2) 0 6 = q11EdgeS004G003082F01LogH0 := by
  have hBridge1 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt2 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge6 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge8 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F01LogH0 = N3.frac (62840412424089544543837753886242180616717917564062127132716192397797837339175347917406334131372859330813956773847024558892) (62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F01LogH1 = N3.frac (19417967246140958233523551672145720282353237387548847644537946163377420607195666899386536364189043) (58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865) := rfl
  have hInt19 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3650803654394750031649 : Int) * (19417967246140958233523551672145720282353237387548847644537946163377420607195666899386536364189043 : Int) * (62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 : Int) = (70891185783128970902982556375526014782643520726391588759100944681128401483819534318669691622453729859611236114469021907 : Int) * 1079707502700830856435489 * 58135672004956711667127304246036483961567850421879985665573117743763975459740633835626171820151865 := rfl
  have hBridge23 : ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH1) = N3.frac (70891185783128970902982556375526014782643520726391588759100944681128401483819534318669691622453729859611236114469021907) (62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 + (70891185783128970902982556375526014782643520726391588759100944681128401483819534318669691622453729859611236114469021907 : Int) * 1) * (62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 : Int) = (62840412424089544543837753886242180616717917564062127132716192397797837339175347917406334131372859330813956773847024558892 : Int) * 1 * 62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH1)) = N3.frac (62840412424089544543837753886242180616717917564062127132716192397797837339175347917406334131372859330813956773847024558892) (62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62840412424089544543837753886242180616717917564062127132716192397797837339175347917406334131372859330813956773847024558892 : Int) * 62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 = (62840412424089544543837753886242180616717917564062127132716192397797837339175347917406334131372859330813956773847024558892 : Int) * 62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082F01LogY ^ 2) * q11EdgeS004G003082F01LogH1)) = q11EdgeS004G003082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F01LogY ^ 2) 0 5 q11EdgeS004G003082F01LogH1 q11EdgeS004G003082F01LogH0 q11EdgeS004G003082F01LogH1_exact hBridge32
theorem q11EdgeS004G003082F01LogP0_exact : (q11EdgeS004G003082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082F01LogP0 := by
  have hBridge1 : q11EdgeS004G003082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082F01LogP1_exact : (q11EdgeS004G003082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082F01LogP1 := by
  have hBridge1 : q11EdgeS004G003082F01LogP1 = N3.frac (3650803654394750031649) (1079707502700830856435489) := rfl
  have hBridge2 : q11EdgeS004G003082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt4 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge8 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge10 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3650803654394750031649 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1 * 1079707502700830856435489 := rfl
  have hBridge15 : (q11EdgeS004G003082F01LogP0 * (q11EdgeS004G003082F01LogY ^ 2)) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3650803654394750031649 : Int) * 1079707502700830856435489 = (3650803654394750031649 : Int) * 1079707502700830856435489 := rfl
  have hBridge19 : (q11EdgeS004G003082F01LogP0 * (q11EdgeS004G003082F01LogY ^ 2)) = q11EdgeS004G003082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F01LogY ^ 2) 0 q11EdgeS004G003082F01LogP0 q11EdgeS004G003082F01LogP1 q11EdgeS004G003082F01LogP0_exact hBridge19
theorem q11EdgeS004G003082F01LogP2_exact : (q11EdgeS004G003082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082F01LogP2 := by
  have hBridge1 : q11EdgeS004G003082F01LogP2 = N3.frac (13328367322942061432077397278378886501659201) (1165768291388464671144128794009056993486818669121) := rfl
  have hBridge2 : q11EdgeS004G003082F01LogP1 = N3.frac (3650803654394750031649) (1079707502700830856435489) := rfl
  have hBridge3 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt4 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge8 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge10 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge9.trans hBridge8
  have hInt11 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1165768291388464671144128794009056993486818669121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3650803654394750031649 : Int) * (3650803654394750031649 : Int) * (1165768291388464671144128794009056993486818669121 : Int) = (13328367322942061432077397278378886501659201 : Int) * 1079707502700830856435489 * 1079707502700830856435489 := rfl
  have hBridge15 : (q11EdgeS004G003082F01LogP1 * (q11EdgeS004G003082F01LogY ^ 2)) = N3.frac (13328367322942061432077397278378886501659201) (1165768291388464671144128794009056993486818669121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1165768291388464671144128794009056993486818669121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1165768291388464671144128794009056993486818669121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13328367322942061432077397278378886501659201 : Int) * 1165768291388464671144128794009056993486818669121 = (13328367322942061432077397278378886501659201 : Int) * 1165768291388464671144128794009056993486818669121 := rfl
  have hBridge19 : (q11EdgeS004G003082F01LogP1 * (q11EdgeS004G003082F01LogY ^ 2)) = q11EdgeS004G003082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F01LogY ^ 2) 1 q11EdgeS004G003082F01LogP1 q11EdgeS004G003082F01LogP2 q11EdgeS004G003082F01LogP1_exact hBridge19
theorem q11EdgeS004G003082F01LogP3_exact : (q11EdgeS004G003082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082F01LogP3 := by
  have hBridge1 : q11EdgeS004G003082F01LogP3 = N3.frac (48659252129712449329081510948821148876166299983463802485762052449) (1258688770622853691755393173597960865064783844035963219375432372972835169) := rfl
  have hBridge2 : q11EdgeS004G003082F01LogP2 = N3.frac (13328367322942061432077397278378886501659201) (1165768291388464671144128794009056993486818669121) := rfl
  have hBridge3 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt4 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge8 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge10 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge9.trans hBridge8
  have hInt11 : (1165768291388464671144128794009056993486818669121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1258688770622853691755393173597960865064783844035963219375432372972835169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13328367322942061432077397278378886501659201 : Int) * (3650803654394750031649 : Int) * (1258688770622853691755393173597960865064783844035963219375432372972835169 : Int) = (48659252129712449329081510948821148876166299983463802485762052449 : Int) * 1165768291388464671144128794009056993486818669121 * 1079707502700830856435489 := rfl
  have hBridge15 : (q11EdgeS004G003082F01LogP2 * (q11EdgeS004G003082F01LogY ^ 2)) = N3.frac (48659252129712449329081510948821148876166299983463802485762052449) (1258688770622853691755393173597960865064783844035963219375432372972835169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1258688770622853691755393173597960865064783844035963219375432372972835169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1258688770622853691755393173597960865064783844035963219375432372972835169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48659252129712449329081510948821148876166299983463802485762052449 : Int) * 1258688770622853691755393173597960865064783844035963219375432372972835169 = (48659252129712449329081510948821148876166299983463802485762052449 : Int) * 1258688770622853691755393173597960865064783844035963219375432372972835169 := rfl
  have hBridge19 : (q11EdgeS004G003082F01LogP2 * (q11EdgeS004G003082F01LogY ^ 2)) = q11EdgeS004G003082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F01LogY ^ 2) 2 q11EdgeS004G003082F01LogP2 q11EdgeS004G003082F01LogP3 q11EdgeS004G003082F01LogP2_exact hBridge19
theorem q11EdgeS004G003082F01LogP4_exact : (q11EdgeS004G003082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082F01LogP4 := by
  have hBridge1 : q11EdgeS004G003082F01LogP4 = N3.frac (177645375495269733298121288661721492572733810029396977392013948263249303722125947958401) (1359015709206780272738040878478774949750936763108882781792618336867209815941988842910741678912641) := rfl
  have hBridge2 : q11EdgeS004G003082F01LogP3 = N3.frac (48659252129712449329081510948821148876166299983463802485762052449) (1258688770622853691755393173597960865064783844035963219375432372972835169) := rfl
  have hBridge3 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt4 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge8 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge10 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge9.trans hBridge8
  have hInt11 : (1258688770622853691755393173597960865064783844035963219375432372972835169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1359015709206780272738040878478774949750936763108882781792618336867209815941988842910741678912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48659252129712449329081510948821148876166299983463802485762052449 : Int) * (3650803654394750031649 : Int) * (1359015709206780272738040878478774949750936763108882781792618336867209815941988842910741678912641 : Int) = (177645375495269733298121288661721492572733810029396977392013948263249303722125947958401 : Int) * 1258688770622853691755393173597960865064783844035963219375432372972835169 * 1079707502700830856435489 := rfl
  have hBridge15 : (q11EdgeS004G003082F01LogP3 * (q11EdgeS004G003082F01LogY ^ 2)) = N3.frac (177645375495269733298121288661721492572733810029396977392013948263249303722125947958401) (1359015709206780272738040878478774949750936763108882781792618336867209815941988842910741678912641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1359015709206780272738040878478774949750936763108882781792618336867209815941988842910741678912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1359015709206780272738040878478774949750936763108882781792618336867209815941988842910741678912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177645375495269733298121288661721492572733810029396977392013948263249303722125947958401 : Int) * 1359015709206780272738040878478774949750936763108882781792618336867209815941988842910741678912641 = (177645375495269733298121288661721492572733810029396977392013948263249303722125947958401 : Int) * 1359015709206780272738040878478774949750936763108882781792618336867209815941988842910741678912641 := rfl
  have hBridge19 : (q11EdgeS004G003082F01LogP3 * (q11EdgeS004G003082F01LogY ^ 2)) = q11EdgeS004G003082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F01LogY ^ 2) 3 q11EdgeS004G003082F01LogP3 q11EdgeS004G003082F01LogP4 q11EdgeS004G003082F01LogP3_exact hBridge19
theorem q11EdgeS004G003082F01LogP5_exact : (q11EdgeS004G003082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082F01LogP5 := by
  have hBridge1 : q11EdgeS004G003082F01LogP5 = N3.frac (648548386044458319639442888250626762866325678472574522422876723184319955498460322682630642255396921685433249) (1467339457518851273133540109009869847837447964649406804923672267735195793348633131033218129760399091970361324258683116449) := rfl
  have hBridge2 : q11EdgeS004G003082F01LogP4 = N3.frac (177645375495269733298121288661721492572733810029396977392013948263249303722125947958401) (1359015709206780272738040878478774949750936763108882781792618336867209815941988842910741678912641) := rfl
  have hBridge3 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt4 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge8 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge10 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge9.trans hBridge8
  have hInt11 : (1359015709206780272738040878478774949750936763108882781792618336867209815941988842910741678912641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1467339457518851273133540109009869847837447964649406804923672267735195793348633131033218129760399091970361324258683116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (177645375495269733298121288661721492572733810029396977392013948263249303722125947958401 : Int) * (3650803654394750031649 : Int) * (1467339457518851273133540109009869847837447964649406804923672267735195793348633131033218129760399091970361324258683116449 : Int) = (648548386044458319639442888250626762866325678472574522422876723184319955498460322682630642255396921685433249 : Int) * 1359015709206780272738040878478774949750936763108882781792618336867209815941988842910741678912641 * 1079707502700830856435489 := rfl
  have hBridge15 : (q11EdgeS004G003082F01LogP4 * (q11EdgeS004G003082F01LogY ^ 2)) = N3.frac (648548386044458319639442888250626762866325678472574522422876723184319955498460322682630642255396921685433249) (1467339457518851273133540109009869847837447964649406804923672267735195793348633131033218129760399091970361324258683116449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1467339457518851273133540109009869847837447964649406804923672267735195793348633131033218129760399091970361324258683116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1467339457518851273133540109009869847837447964649406804923672267735195793348633131033218129760399091970361324258683116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (648548386044458319639442888250626762866325678472574522422876723184319955498460322682630642255396921685433249 : Int) * 1467339457518851273133540109009869847837447964649406804923672267735195793348633131033218129760399091970361324258683116449 = (648548386044458319639442888250626762866325678472574522422876723184319955498460322682630642255396921685433249 : Int) * 1467339457518851273133540109009869847837447964649406804923672267735195793348633131033218129760399091970361324258683116449 := rfl
  have hBridge19 : (q11EdgeS004G003082F01LogP4 * (q11EdgeS004G003082F01LogY ^ 2)) = q11EdgeS004G003082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F01LogY ^ 2) 4 q11EdgeS004G003082F01LogP4 q11EdgeS004G003082F01LogP5 q11EdgeS004G003082F01LogP4_exact hBridge19
theorem q11EdgeS004G003082F01LogP6_exact : (q11EdgeS004G003082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082F01LogP6 := by
  have hBridge1 : q11EdgeS004G003082F01LogP6 = N3.frac (2367722817822925535707335850548433292068236185407272684782133464897803455677532051917326515028109081522426675598673795465026897601) (1584297421292070794719056670418150005747063690407702943211523372527131217647084454406168970406285682029611784091192243143312037071790002043258561) := rfl
  have hBridge2 : q11EdgeS004G003082F01LogP5 = N3.frac (648548386044458319639442888250626762866325678472574522422876723184319955498460322682630642255396921685433249) (1467339457518851273133540109009869847837447964649406804923672267735195793348633131033218129760399091970361324258683116449) := rfl
  have hBridge3 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hInt4 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge8 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge10 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge9.trans hBridge8
  have hInt11 : (1467339457518851273133540109009869847837447964649406804923672267735195793348633131033218129760399091970361324258683116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1584297421292070794719056670418150005747063690407702943211523372527131217647084454406168970406285682029611784091192243143312037071790002043258561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648548386044458319639442888250626762866325678472574522422876723184319955498460322682630642255396921685433249 : Int) * (3650803654394750031649 : Int) * (1584297421292070794719056670418150005747063690407702943211523372527131217647084454406168970406285682029611784091192243143312037071790002043258561 : Int) = (2367722817822925535707335850548433292068236185407272684782133464897803455677532051917326515028109081522426675598673795465026897601 : Int) * 1467339457518851273133540109009869847837447964649406804923672267735195793348633131033218129760399091970361324258683116449 * 1079707502700830856435489 := rfl
  have hBridge15 : (q11EdgeS004G003082F01LogP5 * (q11EdgeS004G003082F01LogY ^ 2)) = N3.frac (2367722817822925535707335850548433292068236185407272684782133464897803455677532051917326515028109081522426675598673795465026897601) (1584297421292070794719056670418150005747063690407702943211523372527131217647084454406168970406285682029611784091192243143312037071790002043258561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1584297421292070794719056670418150005747063690407702943211523372527131217647084454406168970406285682029611784091192243143312037071790002043258561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1584297421292070794719056670418150005747063690407702943211523372527131217647084454406168970406285682029611784091192243143312037071790002043258561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2367722817822925535707335850548433292068236185407272684782133464897803455677532051917326515028109081522426675598673795465026897601 : Int) * 1584297421292070794719056670418150005747063690407702943211523372527131217647084454406168970406285682029611784091192243143312037071790002043258561 = (2367722817822925535707335850548433292068236185407272684782133464897803455677532051917326515028109081522426675598673795465026897601 : Int) * 1584297421292070794719056670418150005747063690407702943211523372527131217647084454406168970406285682029611784091192243143312037071790002043258561 := rfl
  have hBridge19 : (q11EdgeS004G003082F01LogP5 * (q11EdgeS004G003082F01LogY ^ 2)) = q11EdgeS004G003082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F01LogY ^ 2) 5 q11EdgeS004G003082F01LogP5 q11EdgeS004G003082F01LogP6 q11EdgeS004G003082F01LogP5_exact hBridge19
def q11EdgeS004G003082F01LogPositive : QI := ⟨((730119608931 : Rat) / 274877906944), ((1460239217863 : Rat) / 549755813888)⟩
theorem q11EdgeS004G003082F01LogPositive_exact : logPos q11EdgeS004G003082F01LogArgument q11EdgeS004G003082F01LogK = q11EdgeS004G003082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082F01LogArgument q11EdgeS004G003082F01LogK q11EdgeS004G003082F01LogDown q11EdgeS004G003082F01LogUp q11EdgeS004G003082F01LogY q11EdgeS004G003082F01LogH0 q11EdgeS004G003082F01LogP6 q11EdgeS004G003082F01LogPositive
    q11EdgeS004G003082F01LogDown_exact q11EdgeS004G003082F01LogUp_exact q11EdgeS004G003082F01LogY_exact q11EdgeS004G003082F01LogH0_exact q11EdgeS004G003082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F01LogDown = N3.frac (489333933295) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G003082F01LogUp = N3.frac (978667866591) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082F01LogY = N3.frac (-60421880593) (1039089747183) := rfl
  have hBridge7 : q11EdgeS004G003082F01LogH0 = N3.frac (62840412424089544543837753886242180616717917564062127132716192397797837339175347917406334131372859330813956773847024558892) (62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985) := rfl
  have hBridge8 : q11EdgeS004G003082F01LogP6 = N3.frac (2367722817822925535707335850548433292068236185407272684782133464897803455677532051917326515028109081522426675598673795465026897601) (1584297421292070794719056670418150005747063690407702943211523372527131217647084454406168970406285682029611784091192243143312037071790002043258561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (489333933295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489333933294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1039089747183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039089747182 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-60421880593 : Int) * 1 < (0 : Int) * 1039089747183 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60421880592 rfl
  have hBridge16 : q11EdgeS004G003082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G003082F01LogY) = N3.frac (60421880593) (1039089747183) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-60421880593) (1039089747183))
  have hInt18 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-60421880593 : Int) * (62840412424089544543837753886242180616717917564062127132716192397797837339175347917406334131372859330813956773847024558892 : Int) * (65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255 : Int) = (-3796935895903212137167519419279846742703269114619379273646563240817355283861289712954756747147671281647426781687248423145710920382956 : Int) * 1039089747183 * 62769521238306415572934771329866654601935274043335735543957091453116708937691528383087664439750405600954345537732555536985 := rfl
  have hBridge22 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogH0) = N3.frac (-3796935895903212137167519419279846742703269114619379273646563240817355283861289712954756747147671281647426781687248423145710920382956) (65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3796935895903212137167519419279846742703269114619379273646563240817355283861289712954756747147671281647426781687248423145710920382956 : Int) * (65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255 : Int) = (-7593871791806424274335038838559693485406538229238758547293126481634710567722579425909513494295342563294853563374496846291421840765912 : Int) * 1 * 65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogH0)) = N3.frac (-7593871791806424274335038838559693485406538229238758547293126481634710567722579425909513494295342563294853563374496846291421840765912) (65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1584297421292070794719056670418150005747063690407702943211523372527131217647084454406168970406285682029611784091192243143312037071790002043258561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1646227206953056683287162487177045244366286407110339033457426827251512304753175933845955605855046798134222035050954529344834769838206996844396591578990383663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60421880593 : Int) * (2367722817822925535707335850548433292068236185407272684782133464897803455677532051917326515028109081522426675598673795465026897601 : Int) * (1646227206953056683287162487177045244366286407110339033457426827251512304753175933845955605855046798134222035050954529344834769838206996844396591578990383663 : Int) = (143062265375818298936439204555985529936572860802800039233696596435844437346930609553878979398821226962326967244621014858745960114380860157393 : Int) * 1039089747183 * 1584297421292070794719056670418150005747063690407702943211523372527131217647084454406168970406285682029611784091192243143312037071790002043258561 := rfl
  have hBridge32 : ((-q11EdgeS004G003082F01LogY) * q11EdgeS004G003082F01LogP6) = N3.frac (143062265375818298936439204555985529936572860802800039233696596435844437346930609553878979398821226962326967244621014858745960114380860157393) (1646227206953056683287162487177045244366286407110339033457426827251512304753175933845955605855046798134222035050954529344834769838206996844396591578990383663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1039089747183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-60421880593 : Int) * (-60421880593 : Int) * (1079707502700830856435489 : Int) = (3650803654394750031649 : Int) * 1039089747183 * 1039089747183 := rfl
  have hBridge37 : (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) = N3.frac (3650803654394750031649) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G003082F01LogY ^ 2) = (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogY) := pow_two q11EdgeS004G003082F01LogY
  have hBridge39 : (q11EdgeS004G003082F01LogY ^ 2) = N3.frac (3650803654394750031649) (1079707502700830856435489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1079707502700830856435489 - (3650803654394750031649 : Int) * 1) * (1079707502700830856435489 : Int) = (1076056699046436106403840 : Int) * 1 * 1079707502700830856435489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G003082F01LogY ^ 2)) = N3.frac (1076056699046436106403840) (1079707502700830856435489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1646227206953056683287162487177045244366286407110339033457426827251512304753175933845955605855046798134222035050954529344834769838206996844396591578990383663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1079707502700830856435489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1640660836164602906867120062349215634179477710081247995739607075156976837711145691384927389971186351165204016187179703684141913028235945004701877414427361280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1076056699046436106403840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (143062265375818298936439204555985529936572860802800039233696596435844437346930609553878979398821226962326967244621014858745960114380860157393 : Int) * 1079707502700830856435489 * (1640660836164602906867120062349215634179477710081247995739607075156976837711145691384927389971186351165204016187179703684141913028235945004701877414427361280 : Int) = (143062265375818298936439204555985529936572860802800039233696596435844437346930609553878979398821226962326967244621014858745960114380860157393 : Int) * 1646227206953056683287162487177045244366286407110339033457426827251512304753175933845955605855046798134222035050954529344834769838206996844396591578990383663 * (1076056699046436106403840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G003082F01LogY) * q11EdgeS004G003082F01LogP6) / ((1 : Rat) - (q11EdgeS004G003082F01LogY ^ 2))) = N3.frac (143062265375818298936439204555985529936572860802800039233696596435844437346930609553878979398821226962326967244621014858745960114380860157393) (1640660836164602906867120062349215634179477710081247995739607075156976837711145691384927389971186351165204016187179703684141913028235945004701877414427361280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1640660836164602906867120062349215634179477710081247995739607075156976837711145691384927389971186351165204016187179703684141913028235945004701877414427361280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (820330418082301453433560031174607817089738855040623997869803537578488418855572845692463694985593175582602008093589851842070956514117972502350938707213680640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (143062265375818298936439204555985529936572860802800039233696596435844437346930609553878979398821226962326967244621014858745960114380860157393 : Int) * (820330418082301453433560031174607817089738855040623997869803537578488418855572845692463694985593175582602008093589851842070956514117972502350938707213680640 : Int) = (143062265375818298936439204555985529936572860802800039233696596435844437346930609553878979398821226962326967244621014858745960114380860157393 : Int) * 1 * 1640660836164602906867120062349215634179477710081247995739607075156976837711145691384927389971186351165204016187179703684141913028235945004701877414427361280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G003082F01LogY) * q11EdgeS004G003082F01LogP6) / ((1 : Rat) - (q11EdgeS004G003082F01LogY ^ 2)))) = N3.frac (143062265375818298936439204555985529936572860802800039233696596435844437346930609553878979398821226962326967244621014858745960114380860157393) (820330418082301453433560031174607817089738855040623997869803537578488418855572845692463694985593175582602008093589851842070956514117972502350938707213680640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G003082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G003082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G003082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G003082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((978667866591 : Int) * 549755813888 - (489333933295 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G003082F01LogUp - q11EdgeS004G003082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (978667866590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (489333933295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (978667866590 : Int) = (1 : Int) * 1099511627776 * (489333933295 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G003082F01LogUp - q11EdgeS004G003082F01LogDown) / q11EdgeS004G003082F01LogDown) = N3.frac (1) (978667866590) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (820330418082301453433560031174607817089738855040623997869803537578488418855572845692463694985593175582602008093589851842070956514117972502350938707213680640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7593871791806424274335038838559693485406538229238758547293126481634710567722579425909513494295342563294853563374496846291421840765912 : Int) * 820330418082301453433560031174607817089738855040623997869803537578488418855572845692463694985593175582602008093589851842070956514117972502350938707213680640 - (143062265375818298936439204555985529936572860802800039233696596435844437346930609553878979398821226962326967244621014858745960114380860157393 : Int) * 65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255) * (63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280 : Int) = (-7354292951945770406952721029539013213313321799582387212350034896834279591729810252741133913923232944791290696318842041738006400665897812144331933620452231133 : Int) * 65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255 * 820330418082301453433560031174607817089738855040623997869803537578488418855572845692463694985593175582602008093589851842070956514117972502350938707213680640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F01LogY) * q11EdgeS004G003082F01LogP6) / ((1 : Rat) - (q11EdgeS004G003082F01LogY ^ 2))))) = N3.frac (-7354292951945770406952721029539013213313321799582387212350034896834279591729810252741133913923232944791290696318842041738006400665897812144331933620452231133) (63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G003082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6023925990327569190443432083172302428809155639469914229962813605646477532565985595542879535092418148027453863449708804305979123266895664470770099683328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7354292951945770406952721029539013213313321799582387212350034896834279591729810252741133913923232944791290696318842041738006400665897812144331933620452231133 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280) * (6023925990327569190443432083172302428809155639469914229962813605646477532565985595542879535092418148027453863449708804305979123266895664470770099683328000000000000000000000 : Int) = (16000509234029505355312142400002024925557050170532728131757808399130691358612880225666575725819250733451752260333948240478995571026453083132542731330227789620997482812620979 : Int) * 63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F01LogY) * q11EdgeS004G003082F01LogP6) / ((1 : Rat) - (q11EdgeS004G003082F01LogY ^ 2))))) + ((q11EdgeS004G003082F01LogK : Rat) * L2.lo)) = N3.frac (16000509234029505355312142400002024925557050170532728131757808399130691358612880225666575725819250733451752260333948240478995571026453083132542731330227789620997482812620979) (6023925990327569190443432083172302428809155639469914229962813605646477532565985595542879535092418148027453863449708804305979123266895664470770099683328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (820330418082301453433560031174607817089738855040623997869803537578488418855572845692463694985593175582602008093589851842070956514117972502350938707213680640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7593871791806424274335038838559693485406538229238758547293126481634710567722579425909513494295342563294853563374496846291421840765912 : Int) * 820330418082301453433560031174607817089738855040623997869803537578488418855572845692463694985593175582602008093589851842070956514117972502350938707213680640 + (143062265375818298936439204555985529936572860802800039233696596435844437346930609553878979398821226962326967244621014858745960114380860157393 : Int) * 65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255) * (63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280 : Int) = (-7354292951945748375363853153520977001675820177810776980129471265628237602453959132697782486609361647428463277849889843385050729029609565266474318967987992611 : Int) * 65223165954309762452767725638501058827426907408219551632359721141419051187458886727223430015626188291517358088327745319994250456063255 * 820330418082301453433560031174607817089738855040623997869803537578488418855572845692463694985593175582602008093589851842070956514117972502350938707213680640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F01LogY) * q11EdgeS004G003082F01LogP6) / ((1 : Rat) - (q11EdgeS004G003082F01LogY ^ 2))))) = N3.frac (-7354292951945748375363853153520977001675820177810776980129471265628237602453959132697782486609361647428463277849889843385050729029609565266474318967987992611) (63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (978667866590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7354292951945748375363853153520977001675820177810776980129471265628237602453959132697782486609361647428463277849889843385050729029609565266474318967987992611 : Int) * 978667866590 + (1 : Int) * 63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280) * (63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280 : Int) = (-7354292951881206108933438573299703526175917076495537656575205464344681359036597941198688138973088036082068827185983372860860042071295805380357893081504118819 : Int) * 63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280 * 978667866590 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F01LogY) * q11EdgeS004G003082F01LogP6) / ((1 : Rat) - (q11EdgeS004G003082F01LogY ^ 2))))) + ((q11EdgeS004G003082F01LogUp - q11EdgeS004G003082F01LogDown) / q11EdgeS004G003082F01LogDown)) = N3.frac (-7354292951881206108933438573299703526175917076495537656575205464344681359036597941198688138973088036082068827185983372860860042071295805380357893081504118819) (63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G003082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6023925990327569190443432083172302428809155639469914229962813605646477532565985595542879535092418148027453863449708804305979123266895664470770099683328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7354292951881206108933438573299703526175917076495537656575205464344681359036597941198688138973088036082068827185983372860860042071295805380357893081504118819 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280) * (6023925990327569190443432083172302428809155639469914229962813605646477532565985595542879535092418148027453863449708804305979123266895664470770099683328000000000000000000000 : Int) = (16000509234035662686614016963696850911922839699635876474218294715796542038395472217197625474045193473432688376284382101921236074059845768176958386003355578912829842996510541 : Int) * 63165442192337211914384122400444801915909891838128047835974872393543608251879109118319704513890674519860354623206418591839463651587083882681022280455453409280 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F01LogY) * q11EdgeS004G003082F01LogP6) / ((1 : Rat) - (q11EdgeS004G003082F01LogY ^ 2))))) + ((q11EdgeS004G003082F01LogUp - q11EdgeS004G003082F01LogDown) / q11EdgeS004G003082F01LogDown)) + ((q11EdgeS004G003082F01LogK : Rat) * L2.hi)) = N3.frac (16000509234035662686614016963696850911922839699635876474218294715796542038395472217197625474045193473432688376284382101921236074059845768176958386003355578912829842996510541) (6023925990327569190443432083172302428809155639469914229962813605646477532565985595542879535092418148027453863449708804305979123266895664470770099683328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6023925990327569190443432083172302428809155639469914229962813605646477532565985595542879535092418148027453863449708804305979123266895664470770099683328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2920478435724 : Int) * 6023925990327569190443432083172302428809155639469914229962813605646477532565985595542879535092418148027453863449708804305979123266895664470770099683328000000000000000000000 ≤ (16000509234029505355312142400002024925557050170532728131757808399130691358612880225666575725819250733451752260333948240478995571026453083132542731330227789620997482812620979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3693541173751358631253270743348722466990274348849423418302241009684014480993519718215328370490487585080880099155168858085629863643682637978485556643948436103475417216712704 rfl
  have hInt115 : (16000509234029505355312142400002024925557050170532728131757808399130691358612880225666575725819250733451752260333948240478995571026453083132542731330227789620997482812620979 : Int) * 1099511627776 < ((2920478435724 : Int)+1) * 6023925990327569190443432083172302428809155639469914229962813605646477532565985595542879535092418148027453863449708804305979123266895664470770099683328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2330384816576210559190161339823579961818881290620490811660572595962463051572465877327551164601930562946573764294539946220349259623213026492284543039379563896524582783287295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F01LogY) * q11EdgeS004G003082F01LogP6) / ((1 : Rat) - (q11EdgeS004G003082F01LogY ^ 2))))) + ((q11EdgeS004G003082F01LogK : Rat) * L2.lo))) = N3.frac (2920478435724) 1099511627776 := root129_rdn_cert (2920478435724 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6023925990327569190443432083172302428809155639469914229962813605646477532565985595542879535092418148027453863449708804305979123266895664470770099683328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2920478435726 : Int)-1) * 6023925990327569190443432083172302428809155639469914229962813605646477532565985595542879535092418148027453863449708804305979123266895664470770099683328000000000000000000000 < (16000509234035662686614016963696850911922839699635876474218294715796542038395472217197625474045193473432688376284382101921236074059845768176958386003355578912829842996510541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4439672545904008209077751838290447741800278134505116186183505403551391345193649240613719104006653493982038563492558548502307557373534301895152266483561083603818422852386815 rfl
  have hInt119 : (16000509234035662686614016963696850911922839699635876474218294715796542038395472217197625474045193473432688376284382101921236074059845768176958386003355578912829842996510541 : Int) * 1099511627776 ≤ (2920478435726 : Int) * 6023925990327569190443432083172302428809155639469914229962813605646477532565985595542879535092418148027453863449708804305979123266895664470770099683328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1584253444423560981365680244881854687008877504964798043779308202095086187372336354929160431085764654045415299957150255803671565893361362575617833199766916396181577147613184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F01LogY) * q11EdgeS004G003082F01LogP6) / ((1 : Rat) - (q11EdgeS004G003082F01LogY ^ 2))))) + ((q11EdgeS004G003082F01LogUp - q11EdgeS004G003082F01LogDown) / q11EdgeS004G003082F01LogDown)) + ((q11EdgeS004G003082F01LogK : Rat) * L2.hi))) = N3.frac (2920478435726) 1099511627776 := root129_rup_cert (2920478435726 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G003082F01LogPositive.lo = N3.frac (730119608931) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G003082F01LogPositive.hi = N3.frac (1460239217863) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2920478435724 : Int) * 274877906944 = (730119608931 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F01LogY) * q11EdgeS004G003082F01LogP6) / ((1 : Rat) - (q11EdgeS004G003082F01LogY ^ 2))))) + ((q11EdgeS004G003082F01LogK : Rat) * L2.lo))) = q11EdgeS004G003082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2920478435726 : Int) * 549755813888 = (1460239217863 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G003082F01LogY * q11EdgeS004G003082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F01LogY) * q11EdgeS004G003082F01LogP6) / ((1 : Rat) - (q11EdgeS004G003082F01LogY ^ 2))))) + ((q11EdgeS004G003082F01LogUp - q11EdgeS004G003082F01LogDown) / q11EdgeS004G003082F01LogDown)) + ((q11EdgeS004G003082F01LogK : Rat) * L2.hi))) = q11EdgeS004G003082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G003082F01LogValue : QI := ⟨((730119608931 : Rat) / 274877906944), ((1460239217863 : Rat) / 549755813888)⟩
theorem q11EdgeS004G003082F01LogValue_exact : logI q11EdgeS004G003082F01LogArgument = q11EdgeS004G003082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082F01LogArgument q11EdgeS004G003082F01LogK q11EdgeS004G003082F01LogPositive q11EdgeS004G003082F01LogValue q11EdgeS004G003082F01LogK_exact q11EdgeS004G003082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F01LogArgument = N3.frac (658028687909329734046967234469675839530681) (46205039170185988452510448291542025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt7 : (0 : Int) * 46205039170185988452510448291542025000000 < (658028687909329734046967234469675839530681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658028687909329734046967234469675839530680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082F01LogPositive.lo = N3.frac (730119608931) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G003082F01LogPositive.hi = N3.frac (1460239217863) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G003082F01LogValue.lo = N3.frac (730119608931) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G003082F01LogValue.hi = N3.frac (1460239217863) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (730119608931 : Int) * 274877906944 = (730119608931 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G003082F01LogPositive.lo = q11EdgeS004G003082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1460239217863 : Int) * 549755813888 = (1460239217863 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G003082F01LogPositive.hi = q11EdgeS004G003082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082F01AtanMagnitude : Rat := ((801464334796862146709 : Rat) / 125234212410000000000)
def q11EdgeS004G003082F01AtanReduced : Rat := ((125234212410000000000 : Rat) / 801464334796862146709)
def q11EdgeS004G003082F01AtanRatio : Rat := ((-300527485156862146709 : Rat) / 3331091551597448586836)
def q11EdgeS004G003082F01AtanDown : Rat := ((-6199797035 : Rat) / 68719476736)
def q11EdgeS004G003082F01AtanUp : Rat := ((-99196752559 : Rat) / 1099511627776)
def q11EdgeS004G003082F01AtanIndex : Nat := 1
theorem q11EdgeS004G003082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082F01AtanArgument = q11EdgeS004G003082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082F01AtanArgument = N3.frac (801464334796862146709) (125234212410000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (0 : Int) * 125234212410000000000 ≤ (801464334796862146709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 801464334796862146709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082F01AtanMagnitude = N3.frac (801464334796862146709) (125234212410000000000) := rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (801464334796862146709 : Int) * 125234212410000000000 = (801464334796862146709 : Int) * 125234212410000000000 := rfl
  have hBridge11 : q11EdgeS004G003082F01AtanArgument = q11EdgeS004G003082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082F01AtanMagnitude = q11EdgeS004G003082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G003082F01AtanMagnitude = N3.frac (801464334796862146709) (125234212410000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (1 : Int) * 125234212410000000000 < (801464334796862146709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 676230122386862146708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (801464334796862146709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (801464334796862146709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 125234212410000000000 * (801464334796862146709 : Int) = (125234212410000000000 : Int) * 1 * (801464334796862146709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082F01AtanMagnitude) = N3.frac (125234212410000000000) (801464334796862146709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082F01AtanReduced = N3.frac (125234212410000000000) (801464334796862146709) := rfl
  have hInt14 : (801464334796862146709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (801464334796862146709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125234212410000000000 : Int) * 801464334796862146709 = (125234212410000000000 : Int) * 801464334796862146709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082F01AtanMagnitude) = q11EdgeS004G003082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082F01AtanIndex_exact : atIdx q11EdgeS004G003082F01AtanReduced = q11EdgeS004G003082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G003082F01AtanReduced = N3.frac (125234212410000000000) (801464334796862146709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (801464334796862146709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801464334796862146708 rfl
  have hInt12 : (1 : Int) * 801464334796862146709 ≤ (125234212410000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200409364483137853291 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (801464334796862146709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801464334796862146708 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (125234212410000000000 : Int) * 8 < (3 : Int) * 801464334796862146709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1402519305110586440126 rfl
  have hBridge25 : q11EdgeS004G003082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G003082F01AtanIndex]
theorem q11EdgeS004G003082F01AtanRatio_exact : (q11EdgeS004G003082F01AtanReduced - (q11EdgeS004G003082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082F01AtanReduced * ((q11EdgeS004G003082F01AtanIndex : Rat) / 4)) = q11EdgeS004G003082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G003082F01AtanReduced = N3.frac (125234212410000000000) (801464334796862146709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G003082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G003082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G003082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (801464334796862146709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3205857339187448586836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((125234212410000000000 : Int) * 4 - (1 : Int) * 801464334796862146709) * (3205857339187448586836 : Int) = (-300527485156862146709 : Int) * 801464334796862146709 * 4 := rfl
  have hBridge16 : (q11EdgeS004G003082F01AtanReduced - ((q11EdgeS004G003082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-300527485156862146709) (3205857339187448586836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (801464334796862146709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (801464334796862146709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125234212410000000000 : Int) * (1 : Int) * (801464334796862146709 : Int) = (31308553102500000000 : Int) * 801464334796862146709 * 4 := rfl
  have hBridge22 : (q11EdgeS004G003082F01AtanReduced * ((q11EdgeS004G003082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (31308553102500000000) (801464334796862146709) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (801464334796862146709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (801464334796862146709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 801464334796862146709 + (31308553102500000000 : Int) * 1) * (801464334796862146709 : Int) = (832772887899362146709 : Int) * 1 * 801464334796862146709 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082F01AtanReduced * ((q11EdgeS004G003082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (832772887899362146709) (801464334796862146709) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3205857339187448586836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (801464334796862146709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3331091551597448586836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (832772887899362146709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-300527485156862146709 : Int) * 801464334796862146709 * (3331091551597448586836 : Int) = (-300527485156862146709 : Int) * 3205857339187448586836 * (832772887899362146709 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082F01AtanReduced - ((q11EdgeS004G003082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082F01AtanReduced * ((q11EdgeS004G003082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-300527485156862146709) (3331091551597448586836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082F01AtanRatio = N3.frac (-300527485156862146709) (3331091551597448586836) := rfl
  have hInt35 : (3331091551597448586836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3331091551597448586836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-300527485156862146709 : Int) * 3331091551597448586836 = (-300527485156862146709 : Int) * 3331091551597448586836 := rfl
  have hBridge38 : ((q11EdgeS004G003082F01AtanReduced - ((q11EdgeS004G003082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082F01AtanReduced * ((q11EdgeS004G003082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082F01AtanDown_exact : rdn q11EdgeS004G003082F01AtanRatio = q11EdgeS004G003082F01AtanDown := by
  have hBridge1 : q11EdgeS004G003082F01AtanRatio = N3.frac (-300527485156862146709) (3331091551597448586836) := rfl
  have hInt2 : 0 < (3331091551597448586836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-99196752560 : Int) * 3331091551597448586836 ≤ (-300527485156862146709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2269402571242053910976 rfl
  have hInt4 : (-300527485156862146709 : Int) * 1099511627776 < ((-99196752560 : Int)+1) * 3331091551597448586836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061688980355394675859 rfl
  have hBridge5 : (rdn q11EdgeS004G003082F01AtanRatio) = N3.frac (-99196752560) 1099511627776 := root129_rdn_cert (-99196752560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99196752560 : Int) * 68719476736 = (-6199797035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082F01AtanRatio) = q11EdgeS004G003082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082F01AtanUp_exact : rup q11EdgeS004G003082F01AtanRatio = q11EdgeS004G003082F01AtanUp := by
  have hBridge1 : q11EdgeS004G003082F01AtanRatio = N3.frac (-300527485156862146709) (3331091551597448586836) := rfl
  have hInt2 : 0 < (3331091551597448586836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-99196752559 : Int)-1) * 3331091551597448586836 < (-300527485156862146709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2269402571242053910975 rfl
  have hInt4 : (-300527485156862146709 : Int) * 1099511627776 ≤ (-99196752559 : Int) * 3331091551597448586836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1061688980355394675860 rfl
  have hBridge5 : (rup q11EdgeS004G003082F01AtanRatio) = N3.frac (-99196752559) 1099511627776 := root129_rup_cert (-99196752559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082F01AtanUp = N3.frac (-99196752559) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99196752559 : Int) * 1099511627776 = (-99196752559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082F01AtanRatio) = q11EdgeS004G003082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082F01AtanH0 : Rat := ((1623145688230891820224807999521177103711613551880828785784519428897813678928007185760201337439988405343118498393 : Rat) / (693 * 2 ^ 360))
def q11EdgeS004G003082F01AtanH1 : Rat := ((114323864544233415786266739132298588907603723267904331193840325284697547800100105566851551 : Rat) / (693 * 2 ^ 288))
def q11EdgeS004G003082F01AtanH2 : Rat := ((72559780050333140592204029881846449520897160149746600536496144058573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS004G003082F01AtanH3 : Rat := ((2193890130413867668723270060330283558565545359 : Rat) / (693 * 2 ^ 144))
def q11EdgeS004G003082F01AtanH4 : Rat := ((51600093962089344229631 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G003082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082F01AtanP1 : Rat := ((38437483275194791225 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G003082F01AtanP2 : Rat := ((1477440120530879294531146467371337000625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G003082F01AtanP3 : Rat := ((56789079923007449375527098934269956996945787311114569515625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G003082F01AtanP4 : Rat := ((2182829309754299137517057586343256205027175565256805878534582251783171250390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G003082F01AtanP5 : Rat := ((83902465086285863452871770380294169895411377856713241722741127468694436345038588016545246572265625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G003082F01AtanP6 : Rat := ((3224999598501727772293369778754365166855179552826405879360541321061479337675480994521907927634224208642660547119140625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G003082F01AtanH6_exact : hsum (-q11EdgeS004G003082F01AtanDown ^ 2) 6 0 = q11EdgeS004G003082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge8 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (-38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082F01AtanH5_exact : hsum (-q11EdgeS004G003082F01AtanDown ^ 2) 5 1 = q11EdgeS004G003082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge8 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (-38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-38437483275194791225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH6)) = q11EdgeS004G003082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F01AtanDown ^ 2) 5 0 q11EdgeS004G003082F01AtanH6 q11EdgeS004G003082F01AtanH5 q11EdgeS004G003082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce00bb58514295c8 : q11EdgeS004G003082F01AtanH4 = N3.frac (51600093962089344229631) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanH4_exact : hsum (-q11EdgeS004G003082F01AtanDown ^ 2) 4 2 = q11EdgeS004G003082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge8 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (-38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F01AtanH4 = N3.frac (51600093962089344229631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ce00bb58514295c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38437483275194791225 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-38437483275194791225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH5) = N3.frac (-38437483275194791225) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-38437483275194791225 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51600093962089344229631 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH5)) = N3.frac (51600093962089344229631) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51600093962089344229631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51600093962089344229631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH5)) = q11EdgeS004G003082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F01AtanDown ^ 2) 4 1 q11EdgeS004G003082F01AtanH5 q11EdgeS004G003082F01AtanH4 q11EdgeS004G003082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e05615422e1452f5 : q11EdgeS004G003082F01AtanH3 = N3.frac (2193890130413867668723270060330283558565545359) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanH3_exact : hsum (-q11EdgeS004G003082F01AtanDown ^ 2) 3 3 = q11EdgeS004G003082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge8 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (-38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F01AtanH3 = N3.frac (2193890130413867668723270060330283558565545359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e05615422e1452f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F01AtanH4 = N3.frac (51600093962089344229631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ce00bb58514295c8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-38437483275194791225 : Int) * (51600093962089344229631 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-1983377748666288898395149808843461503787975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH4) = N3.frac (-1983377748666288898395149808843461503787975) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-1983377748666288898395149808843461503787975 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2193890130413867668723270060330283558565545359 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH4)) = N3.frac (2193890130413867668723270060330283558565545359) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2193890130413867668723270060330283558565545359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2193890130413867668723270060330283558565545359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH4)) = q11EdgeS004G003082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F01AtanDown ^ 2) 3 2 q11EdgeS004G003082F01AtanH4 q11EdgeS004G003082F01AtanH3 q11EdgeS004G003082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b80d8d802231d9f2 : q11EdgeS004G003082F01AtanH2 = N3.frac (72559780050333140592204029881846449520897160149746600536496144058573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanH2_exact : hsum (-q11EdgeS004G003082F01AtanDown ^ 2) 2 4 = q11EdgeS004G003082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge8 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (-38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F01AtanH2 = N3.frac (72559780050333140592204029881846449520897160149746600536496144058573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b80d8d802231d9f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F01AtanH3 = N3.frac (2193890130413867668723270060330283558565545359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e05615422e1452f5
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-38437483275194791225 : Int) * (2193890130413867668723270060330283558565545359 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-84327615195397957890632660587432015219428192566786712548272674775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH3) = N3.frac (-84327615195397957890632660587432015219428192566786712548272674775) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-84327615195397957890632660587432015219428192566786712548272674775 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72559780050333140592204029881846449520897160149746600536496144058573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH3)) = N3.frac (72559780050333140592204029881846449520897160149746600536496144058573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72559780050333140592204029881846449520897160149746600536496144058573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72559780050333140592204029881846449520897160149746600536496144058573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH3)) = q11EdgeS004G003082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F01AtanDown ^ 2) 2 3 q11EdgeS004G003082F01AtanH3 q11EdgeS004G003082F01AtanH2 q11EdgeS004G003082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_872848be890bf0e3 : q11EdgeS004G003082F01AtanH1 = N3.frac (114323864544233415786266739132298588907603723267904331193840325284697547800100105566851551) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanH1_exact : hsum (-q11EdgeS004G003082F01AtanDown ^ 2) 1 5 = q11EdgeS004G003082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge8 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (-38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F01AtanH1 = N3.frac (114323864544233415786266739132298588907603723267904331193840325284697547800100105566851551) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_872848be890bf0e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F01AtanH2 = N3.frac (72559780050333140592204029881846449520897160149746600536496144058573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b80d8d802231d9f2
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-38437483275194791225 : Int) * (72559780050333140592204029881846449520897160149746600536496144058573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-557803066427298551626560189617025155601647566282991534906853377622296009795104181284385 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH2) = N3.frac (-557803066427298551626560189617025155601647566282991534906853377622296009795104181284385) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-557803066427298551626560189617025155601647566282991534906853377622296009795104181284385 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114323864544233415786266739132298588907603723267904331193840325284697547800100105566851551 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH2)) = N3.frac (114323864544233415786266739132298588907603723267904331193840325284697547800100105566851551) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114323864544233415786266739132298588907603723267904331193840325284697547800100105566851551 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114323864544233415786266739132298588907603723267904331193840325284697547800100105566851551 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH2)) = q11EdgeS004G003082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F01AtanDown ^ 2) 1 4 q11EdgeS004G003082F01AtanH2 q11EdgeS004G003082F01AtanH1 q11EdgeS004G003082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9bdd76eaae60e762 : q11EdgeS004G003082F01AtanH0 = N3.frac (1623145688230891820224807999521177103711613551880828785784519428897813678928007185760201337439988405343118498393) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanH0_exact : hsum (-q11EdgeS004G003082F01AtanDown ^ 2) 0 6 = q11EdgeS004G003082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge8 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (-38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F01AtanH0 = N3.frac (1623145688230891820224807999521177103711613551880828785784519428897813678928007185760201337439988405343118498393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_9bdd76eaae60e762
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F01AtanH1 = N3.frac (114323864544233415786266739132298588907603723267904331193840325284697547800100105566851551) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_872848be890bf0e3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-38437483275194791225 : Int) * (114323864544233415786266739132298588907603723267904331193840325284697547800100105566851551 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-4394321631374606702602054053833456259734454512636884615633214374007175476416465560142068440656305858012439975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH1) = N3.frac (-4394321631374606702602054053833456259734454512636884615633214374007175476416465560142068440656305858012439975) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-4394321631374606702602054053833456259734454512636884615633214374007175476416465560142068440656305858012439975 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1623145688230891820224807999521177103711613551880828785784519428897813678928007185760201337439988405343118498393 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH1)) = N3.frac (1623145688230891820224807999521177103711613551880828785784519428897813678928007185760201337439988405343118498393) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1623145688230891820224807999521177103711613551880828785784519428897813678928007185760201337439988405343118498393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1623145688230891820224807999521177103711613551880828785784519428897813678928007185760201337439988405343118498393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082F01AtanDown ^ 2)) * q11EdgeS004G003082F01AtanH1)) = q11EdgeS004G003082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F01AtanDown ^ 2) 0 5 q11EdgeS004G003082F01AtanH1 q11EdgeS004G003082F01AtanH0 q11EdgeS004G003082F01AtanH1_exact hBridge33
theorem q11EdgeS004G003082F01AtanP0_exact : (q11EdgeS004G003082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G003082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3193023e8601b231 : q11EdgeS004G003082F01AtanP1 = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanP1_exact : (q11EdgeS004G003082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G003082F01AtanP1 = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_3193023e8601b231
  have hBridge2 : q11EdgeS004G003082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge10 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (38437483275194791225 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F01AtanP0 * (q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38437483275194791225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (38437483275194791225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F01AtanP0 * (q11EdgeS004G003082F01AtanDown ^ 2)) = q11EdgeS004G003082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F01AtanDown ^ 2) 0 q11EdgeS004G003082F01AtanP0 q11EdgeS004G003082F01AtanP1 q11EdgeS004G003082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_57043601581c4548 : q11EdgeS004G003082F01AtanP2 = N3.frac (1477440120530879294531146467371337000625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanP2_exact : (q11EdgeS004G003082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G003082F01AtanP2 = N3.frac (1477440120530879294531146467371337000625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_57043601581c4548
  have hBridge2 : q11EdgeS004G003082F01AtanP1 = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_3193023e8601b231
  have hBridge3 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge10 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38437483275194791225 : Int) * (38437483275194791225 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1477440120530879294531146467371337000625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F01AtanP1 * (q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (1477440120530879294531146467371337000625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1477440120530879294531146467371337000625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1477440120530879294531146467371337000625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F01AtanP1 * (q11EdgeS004G003082F01AtanDown ^ 2)) = q11EdgeS004G003082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F01AtanDown ^ 2) 1 q11EdgeS004G003082F01AtanP1 q11EdgeS004G003082F01AtanP2 q11EdgeS004G003082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0a34b7374182723f : q11EdgeS004G003082F01AtanP3 = N3.frac (56789079923007449375527098934269956996945787311114569515625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanP3_exact : (q11EdgeS004G003082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G003082F01AtanP3 = N3.frac (56789079923007449375527098934269956996945787311114569515625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0a34b7374182723f
  have hBridge2 : q11EdgeS004G003082F01AtanP2 = N3.frac (1477440120530879294531146467371337000625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_57043601581c4548
  have hBridge3 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge10 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1477440120530879294531146467371337000625 : Int) * (38437483275194791225 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (56789079923007449375527098934269956996945787311114569515625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F01AtanP2 * (q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (56789079923007449375527098934269956996945787311114569515625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56789079923007449375527098934269956996945787311114569515625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (56789079923007449375527098934269956996945787311114569515625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F01AtanP2 * (q11EdgeS004G003082F01AtanDown ^ 2)) = q11EdgeS004G003082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F01AtanDown ^ 2) 2 q11EdgeS004G003082F01AtanP2 q11EdgeS004G003082F01AtanP3 q11EdgeS004G003082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_39fe67974b29e2f5 : q11EdgeS004G003082F01AtanP4 = N3.frac (2182829309754299137517057586343256205027175565256805878534582251783171250390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanP4_exact : (q11EdgeS004G003082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G003082F01AtanP4 = N3.frac (2182829309754299137517057586343256205027175565256805878534582251783171250390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_39fe67974b29e2f5
  have hBridge2 : q11EdgeS004G003082F01AtanP3 = N3.frac (56789079923007449375527098934269956996945787311114569515625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0a34b7374182723f
  have hBridge3 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge10 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56789079923007449375527098934269956996945787311114569515625 : Int) * (38437483275194791225 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (2182829309754299137517057586343256205027175565256805878534582251783171250390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F01AtanP3 * (q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (2182829309754299137517057586343256205027175565256805878534582251783171250390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2182829309754299137517057586343256205027175565256805878534582251783171250390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (2182829309754299137517057586343256205027175565256805878534582251783171250390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F01AtanP3 * (q11EdgeS004G003082F01AtanDown ^ 2)) = q11EdgeS004G003082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F01AtanDown ^ 2) 3 q11EdgeS004G003082F01AtanP3 q11EdgeS004G003082F01AtanP4 q11EdgeS004G003082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_96ba700667474d4b : q11EdgeS004G003082F01AtanP5 = N3.frac (83902465086285863452871770380294169895411377856713241722741127468694436345038588016545246572265625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanP5_exact : (q11EdgeS004G003082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G003082F01AtanP5 = N3.frac (83902465086285863452871770380294169895411377856713241722741127468694436345038588016545246572265625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_96ba700667474d4b
  have hBridge2 : q11EdgeS004G003082F01AtanP4 = N3.frac (2182829309754299137517057586343256205027175565256805878534582251783171250390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_39fe67974b29e2f5
  have hBridge3 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge10 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2182829309754299137517057586343256205027175565256805878534582251783171250390625 : Int) * (38437483275194791225 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (83902465086285863452871770380294169895411377856713241722741127468694436345038588016545246572265625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F01AtanP4 * (q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (83902465086285863452871770380294169895411377856713241722741127468694436345038588016545246572265625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83902465086285863452871770380294169895411377856713241722741127468694436345038588016545246572265625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (83902465086285863452871770380294169895411377856713241722741127468694436345038588016545246572265625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F01AtanP4 * (q11EdgeS004G003082F01AtanDown ^ 2)) = q11EdgeS004G003082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F01AtanDown ^ 2) 4 q11EdgeS004G003082F01AtanP4 q11EdgeS004G003082F01AtanP5 q11EdgeS004G003082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_95be2997a5e20f1d : q11EdgeS004G003082F01AtanP6 = N3.frac (3224999598501727772293369778754365166855179552826405879360541321061479337675480994521907927634224208642660547119140625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanP6_exact : (q11EdgeS004G003082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G003082F01AtanP6 = N3.frac (3224999598501727772293369778754365166855179552826405879360541321061479337675480994521907927634224208642660547119140625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_95be2997a5e20f1d
  have hBridge2 : q11EdgeS004G003082F01AtanP5 = N3.frac (83902465086285863452871770380294169895411377856713241722741127468694436345038588016545246572265625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_96ba700667474d4b
  have hBridge3 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6199797035 : Int) * (-6199797035 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38437483275194791225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F01AtanDown ^ 2) = (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanDown) := pow_two q11EdgeS004G003082F01AtanDown
  have hBridge10 : (q11EdgeS004G003082F01AtanDown ^ 2) = N3.frac (38437483275194791225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83902465086285863452871770380294169895411377856713241722741127468694436345038588016545246572265625 : Int) * (38437483275194791225 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (3224999598501727772293369778754365166855179552826405879360541321061479337675480994521907927634224208642660547119140625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F01AtanP5 * (q11EdgeS004G003082F01AtanDown ^ 2)) = N3.frac (3224999598501727772293369778754365166855179552826405879360541321061479337675480994521907927634224208642660547119140625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3224999598501727772293369778754365166855179552826405879360541321061479337675480994521907927634224208642660547119140625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (3224999598501727772293369778754365166855179552826405879360541321061479337675480994521907927634224208642660547119140625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F01AtanP5 * (q11EdgeS004G003082F01AtanDown ^ 2)) = q11EdgeS004G003082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F01AtanDown ^ 2) 5 q11EdgeS004G003082F01AtanP5 q11EdgeS004G003082F01AtanP6 q11EdgeS004G003082F01AtanP5_exact hBridge19
def q11EdgeS004G003082F01AtanSeries : QI := ⟨((-617785932188524745372696921510189555688997236709075896822553488760902839099766747964121270846532793983953240034718253292680051187317559671782615 : Rat) / (9009 * 2 ^ 468)), ((-617785932182252287894786463500337004700262167270062661852400421872496901916562726771102548720786230042252158204219214506099156546653421081854761 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS004G003082F01AtanShifted : QI := ⟨((507487887063275129594707167892364678758419691791115165368721302677683813656063107221146319556681079325503450149094514970508714806495050896336809236318370423869 : Rat) / (4295825958251953125 * 2 ^ 468)), ((507487887066266070399972021460640789431148369922196734486066824289479594009612039215753832607359319326767397671213442556190743954721866194964250939868587203523 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS004G003082F01AtanPositive : QI := ⟨((4635370025457290643362639043708808854394486576710483611612594221088666235452301657531313770502619753598678072749433976464758790665653564577846130674236602213437 : Rat) / (4295825958251953125 * 2 ^ 468)), ((4635370025460281584184274122445032771259612400304722762854919630246542136818540452536967231919831998328056158211253643955783093706757509868981605442967292582851 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS004G003082F01AtanValue : QI := ⟨((1556680861059 : Rat) / 1099511627776), ((1556680861061 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2cb6301e668a88af : q11EdgeS004G003082F01AtanSeries.lo = N3.frac (-617785932188524745372696921510189555688997236709075896822553488760902839099766747964121270846532793983953240034718253292680051187317559671782615) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7edccbfd11f3f27 : q11EdgeS004G003082F01AtanSeries.hi = N3.frac (-617785932182252287894786463500337004700262167270062661852400421872496901916562726771102548720786230042252158204219214506099156546653421081854761) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanSeries_exact : atser q11EdgeS004G003082F01AtanRatio = q11EdgeS004G003082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082F01AtanRatio q11EdgeS004G003082F01AtanDown q11EdgeS004G003082F01AtanUp q11EdgeS004G003082F01AtanH0 q11EdgeS004G003082F01AtanP6 q11EdgeS004G003082F01AtanSeries
    q11EdgeS004G003082F01AtanDown_exact q11EdgeS004G003082F01AtanUp_exact q11EdgeS004G003082F01AtanH0_exact q11EdgeS004G003082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F01AtanDown = N3.frac (-6199797035) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G003082F01AtanUp = N3.frac (-99196752559) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082F01AtanH0 = N3.frac (1623145688230891820224807999521177103711613551880828785784519428897813678928007185760201337439988405343118498393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_9bdd76eaae60e762
  have hBridge7 : q11EdgeS004G003082F01AtanP6 = N3.frac (3224999598501727772293369778754365166855179552826405879360541321061479337675480994521907927634224208642660547119140625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_95be2997a5e20f1d
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6199797035 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6199797034 rfl
  have hBridge11 : q11EdgeS004G003082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-6199797035 : Int) * (1623145688230891820224807999521177103711613551880828785784519428897813678928007185760201337439988405343118498393 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (-10063173825266917502435517668875675227301149194016580979449513704180558564600300928734790472863474605880644223990573664755 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanH0) = N3.frac (-10063173825266917502435517668875675227301149194016580979449513704180558564600300928734790472863474605880644223990573664755) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G003082F01AtanDown) = N3.frac (6199797035) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6199797035) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6199797035 : Int) * (3224999598501727772293369778754365166855179552826405879360541321061479337675480994521907927634224208642660547119140625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (19994342948667202285041589104479919154776022466005777040566051778311942650434210862035776012289657813267988234540725838623046875 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G003082F01AtanDown) * q11EdgeS004G003082F01AtanP6) = N3.frac (19994342948667202285041589104479919154776022466005777040566051778311942650434210862035776012289657813267988234540725838623046875) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19994342948667202285041589104479919154776022466005777040566051778311942650434210862035776012289657813267988234540725838623046875 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (19994342948667202285041589104479919154776022466005777040566051778311942650434210862035776012289657813267988234540725838623046875 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G003082F01AtanDown) * q11EdgeS004G003082F01AtanP6) / (13 : Rat)) = N3.frac (19994342948667202285041589104479919154776022466005777040566051778311942650434210862035776012289657813267988234540725838623046875) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-10063173825266917502435517668875675227301149194016580979449513704180558564600300928734790472863474605880644223990573664755 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (19994342948667202285041589104479919154776022466005777040566051778311942650434210862035776012289657813267988234540725838623046875 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (-617785932188524745372696921510189555688997236709075896822553488760902839099766747964121270846532793983953240034718253292680051187317559671782615 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanH0) - (((-q11EdgeS004G003082F01AtanDown) * q11EdgeS004G003082F01AtanP6) / (13 : Rat))) = N3.frac (-617785932188524745372696921510189555688997236709075896822553488760902839099766747964121270846532793983953240034718253292680051187317559671782615) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-10063173825266917502435517668875675227301149194016580979449513704180558564600300928734790472863474605880644223990573664755 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (19994342948667202285041589104479919154776022466005777040566051778311942650434210862035776012289657813267988234540725838623046875 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (-617785932188497033213370068767822488046498427541127377255415604753924614552002007611607769030278012398400206568989063860986977741305228128813865 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanH0) + (((-q11EdgeS004G003082F01AtanDown) * q11EdgeS004G003082F01AtanP6) / (13 : Rat))) = N3.frac (-617785932188497033213370068767822488046498427541127377255415604753924614552002007611607769030278012398400206568989063860986977741305228128813865) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-99196752559 : Int) * 68719476736 - (-6199797035 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS004G003082F01AtanUp - q11EdgeS004G003082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-617785932188497033213370068767822488046498427541127377255415604753924614552002007611607769030278012398400206568989063860986977741305228128813865 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (-617785932182252287894786463500337004700262167270062661852400421872496901916562726771102548720786230042252158204219214506099156546653421081854761 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanH0) + (((-q11EdgeS004G003082F01AtanDown) * q11EdgeS004G003082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G003082F01AtanUp - q11EdgeS004G003082F01AtanDown)) = N3.frac (-617785932182252287894786463500337004700262167270062661852400421872496901916562726771102548720786230042252158204219214506099156546653421081854761) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G003082F01AtanSeries.lo = N3.frac (-617785932188524745372696921510189555688997236709075896822553488760902839099766747964121270846532793983953240034718253292680051187317559671782615) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2cb6301e668a88af
  have hBridge53 : q11EdgeS004G003082F01AtanSeries.hi = N3.frac (-617785932182252287894786463500337004700262167270062661852400421872496901916562726771102548720786230042252158204219214506099156546653421081854761) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a7edccbfd11f3f27
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-617785932188524745372696921510189555688997236709075896822553488760902839099766747964121270846532793983953240034718253292680051187317559671782615 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (-617785932188524745372696921510189555688997236709075896822553488760902839099766747964121270846532793983953240034718253292680051187317559671782615 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanH0) - (((-q11EdgeS004G003082F01AtanDown) * q11EdgeS004G003082F01AtanP6) / (13 : Rat))) = q11EdgeS004G003082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-617785932182252287894786463500337004700262167270062661852400421872496901916562726771102548720786230042252158204219214506099156546653421081854761 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (-617785932182252287894786463500337004700262167270062661852400421872496901916562726771102548720786230042252158204219214506099156546653421081854761 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G003082F01AtanDown * q11EdgeS004G003082F01AtanH0) + (((-q11EdgeS004G003082F01AtanDown) * q11EdgeS004G003082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G003082F01AtanUp - q11EdgeS004G003082F01AtanDown)) = q11EdgeS004G003082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_93361bb3b0b4e0f0 : q11EdgeS004G003082F01AtanShifted.lo = N3.frac (507487887063275129594707167892364678758419691791115165368721302677683813656063107221146319556681079325503450149094514970508714806495050896336809236318370423869) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_faf71981250508b6 : q11EdgeS004G003082F01AtanShifted.hi = N3.frac (507487887066266070399972021460640789431148369922196734486066824289479594009612039215753832607359319326767397671213442556190743954721866194964250939868587203523) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanShifted_exact : atanS q11EdgeS004G003082F01AtanReduced = q11EdgeS004G003082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082F01AtanReduced q11EdgeS004G003082F01AtanRatio q11EdgeS004G003082F01AtanIndex q11EdgeS004G003082F01AtanSeries q11EdgeS004G003082F01AtanShifted
    q11EdgeS004G003082F01AtanIndex_exact q11EdgeS004G003082F01AtanRatio_exact q11EdgeS004G003082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082F01AtanSeries.lo = N3.frac (-617785932188524745372696921510189555688997236709075896822553488760902839099766747964121270846532793983953240034718253292680051187317559671782615) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2cb6301e668a88af
  have hBridge9 : q11EdgeS004G003082F01AtanSeries.hi = N3.frac (-617785932182252287894786463500337004700262167270062661852400421872496901916562726771102548720786230042252158204219214506099156546653421081854761) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a7edccbfd11f3f27
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (-617785932188524745372696921510189555688997236709075896822553488760902839099766747964121270846532793983953240034718253292680051187317559671782615 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (507487887063275129594707167892364678758419691791115165368721302677683813656063107221146319556681079325503450149094514970508714806495050896336809236318370423869 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G003082F01AtanSeries.lo) = N3.frac (507487887063275129594707167892364678758419691791115165368721302677683813656063107221146319556681079325503450149094514970508714806495050896336809236318370423869) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (-617785932182252287894786463500337004700262167270062661852400421872496901916562726771102548720786230042252158204219214506099156546653421081854761 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (507487887066266070399972021460640789431148369922196734486066824289479594009612039215753832607359319326767397671213442556190743954721866194964250939868587203523 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G003082F01AtanSeries.hi) = N3.frac (507487887066266070399972021460640789431148369922196734486066824289479594009612039215753832607359319326767397671213442556190743954721866194964250939868587203523) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082F01AtanShifted.lo = N3.frac (507487887063275129594707167892364678758419691791115165368721302677683813656063107221146319556681079325503450149094514970508714806495050896336809236318370423869) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_93361bb3b0b4e0f0
  have hBridge21 : q11EdgeS004G003082F01AtanShifted.hi = N3.frac (507487887066266070399972021460640789431148369922196734486066824289479594009612039215753832607359319326767397671213442556190743954721866194964250939868587203523) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_faf71981250508b6
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (507487887063275129594707167892364678758419691791115165368721302677683813656063107221146319556681079325503450149094514970508714806495050896336809236318370423869 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (507487887063275129594707167892364678758419691791115165368721302677683813656063107221146319556681079325503450149094514970508714806495050896336809236318370423869 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G003082F01AtanSeries.lo) = q11EdgeS004G003082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (507487887066266070399972021460640789431148369922196734486066824289479594009612039215753832607359319326767397671213442556190743954721866194964250939868587203523 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (507487887066266070399972021460640789431148369922196734486066824289479594009612039215753832607359319326767397671213442556190743954721866194964250939868587203523 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G003082F01AtanSeries.hi) = q11EdgeS004G003082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d453f14717ae93b4 : q11EdgeS004G003082F01AtanPositive.lo = N3.frac (4635370025457290643362639043708808854394486576710483611612594221088666235452301657531313770502619753598678072749433976464758790665653564577846130674236602213437) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b7e03413335e3da : q11EdgeS004G003082F01AtanPositive.hi = N3.frac (4635370025460281584184274122445032771259612400304722762854919630246542136818540452536967231919831998328056158211253643955783093706757509868981605442967292582851) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F01AtanPositive_exact : atanP q11EdgeS004G003082F01AtanMagnitude = q11EdgeS004G003082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082F01AtanMagnitude q11EdgeS004G003082F01AtanReduced q11EdgeS004G003082F01AtanShifted q11EdgeS004G003082F01AtanPositive
    q11EdgeS004G003082F01AtanReduced_exact q11EdgeS004G003082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F01AtanMagnitude = N3.frac (801464334796862146709) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (1 : Int) * 125234212410000000000 < (801464334796862146709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 676230122386862146708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082F01AtanShifted.lo = N3.frac (507487887063275129594707167892364678758419691791115165368721302677683813656063107221146319556681079325503450149094514970508714806495050896336809236318370423869) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_93361bb3b0b4e0f0
  have hBridge24 : q11EdgeS004G003082F01AtanShifted.hi = N3.frac (507487887066266070399972021460640789431148369922196734486066824289479594009612039215753832607359319326767397671213442556190743954721866194964250939868587203523) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_faf71981250508b6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (507487887066266070399972021460640789431148369922196734486066824289479594009612039215753832607359319326767397671213442556190743954721866194964250939868587203523 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4635370025457290643362639043708808854394486576710483611612594221088666235452301657531313770502619753598678072749433976464758790665653564577846130674236602213437 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082F01AtanShifted.hi) = N3.frac (4635370025457290643362639043708808854394486576710483611612594221088666235452301657531313770502619753598678072749433976464758790665653564577846130674236602213437) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (507487887063275129594707167892364678758419691791115165368721302677683813656063107221146319556681079325503450149094514970508714806495050896336809236318370423869 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4635370025460281584184274122445032771259612400304722762854919630246542136818540452536967231919831998328056158211253643955783093706757509868981605442967292582851 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082F01AtanShifted.lo) = N3.frac (4635370025460281584184274122445032771259612400304722762854919630246542136818540452536967231919831998328056158211253643955783093706757509868981605442967292582851) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082F01AtanPositive.lo = N3.frac (4635370025457290643362639043708808854394486576710483611612594221088666235452301657531313770502619753598678072749433976464758790665653564577846130674236602213437) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d453f14717ae93b4
  have hBridge46 : q11EdgeS004G003082F01AtanPositive.hi = N3.frac (4635370025460281584184274122445032771259612400304722762854919630246542136818540452536967231919831998328056158211253643955783093706757509868981605442967292582851) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b7e03413335e3da
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (4635370025457290643362639043708808854394486576710483611612594221088666235452301657531313770502619753598678072749433976464758790665653564577846130674236602213437 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4635370025457290643362639043708808854394486576710483611612594221088666235452301657531313770502619753598678072749433976464758790665653564577846130674236602213437 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082F01AtanShifted.hi) = q11EdgeS004G003082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (4635370025460281584184274122445032771259612400304722762854919630246542136818540452536967231919831998328056158211253643955783093706757509868981605442967292582851 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4635370025460281584184274122445032771259612400304722762854919630246542136818540452536967231919831998328056158211253643955783093706757509868981605442967292582851 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082F01AtanShifted.lo) = q11EdgeS004G003082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082F01AtanValue_exact : atanI q11EdgeS004G003082F01AtanArgument = q11EdgeS004G003082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082F01AtanArgument q11EdgeS004G003082F01AtanMagnitude q11EdgeS004G003082F01AtanPositive q11EdgeS004G003082F01AtanValue
    q11EdgeS004G003082F01AtanMagnitude_exact q11EdgeS004G003082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F01AtanArgument = N3.frac (801464334796862146709) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (0 : Int) * 125234212410000000000 ≤ (801464334796862146709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 801464334796862146709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082F01AtanPositive.lo = N3.frac (4635370025457290643362639043708808854394486576710483611612594221088666235452301657531313770502619753598678072749433976464758790665653564577846130674236602213437) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d453f14717ae93b4
  have hBridge10 : q11EdgeS004G003082F01AtanPositive.hi = N3.frac (4635370025460281584184274122445032771259612400304722762854919630246542136818540452536967231919831998328056158211253643955783093706757509868981605442967292582851) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b7e03413335e3da
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1556680861059 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (4635370025457290643362639043708808854394486576710483611612594221088666235452301657531313770502619753598678072749433976464758790665653564577846130674236602213437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 483427740221421435040374981684047140927063640939844780217973081048471165179006856169935626131946075131370520191585648081445575683228374525090885855520449626112 rfl
  have hInt13 : (4635370025457290643362639043708808854394486576710483611612594221088666235452301657531313770502619753598678072749433976464758790665653564577846130674236602213437 : Int) * 1099511627776 < ((1556680861059 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2790617293368139803439054110947469284068913868276179422319999521160718508127794089452891961808201905937084258383840350420161037352866343426909114144479550373887 rfl
  have hBridge14 : (rdn q11EdgeS004G003082F01AtanPositive.lo) = N3.frac (1556680861059) 1099511627776 := root129_rdn_cert (1556680861059 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1556680861061 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (4635370025460281584184274122445032771259612400304722762854919630246542136818540452536967231919831998328056158211253643955783093706757509868981605442967292582851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 497956918009532495688429657049524063085602250401683828341350160635721319259022395954955104669173448330699043643360955879944885719149742878749399298154352869375 rfl
  have hInt17 : (4635370025460281584184274122445032771259612400304722762854919630246542136818540452536967231919831998328056158211253643955783093706757509868981605442967292582851 : Int) * 1099511627776 ≤ (1556680861061 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2776088115580028742790999435581992361910375258814340374196622441573468354047778549667872483270974532737755734932065042621661727316944975073250600701845647130624 rfl
  have hBridge18 : (rup q11EdgeS004G003082F01AtanPositive.hi) = N3.frac (1556680861061) 1099511627776 := root129_rup_cert (1556680861061 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082F01AtanValue.lo = N3.frac (1556680861059) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G003082F01AtanValue.hi = N3.frac (1556680861061) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1556680861059 : Int) * 1099511627776 = (1556680861059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082F01AtanPositive.lo) = q11EdgeS004G003082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1556680861061 : Int) * 1099511627776 = (1556680861061 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082F01AtanPositive.hi) = q11EdgeS004G003082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082F01 : EV := ⟨⟨((281491015485 : Rat) / 137438953472), ((2251928123885 : Rat) / 1099511627776)⟩, ⟨((730119608931 : Rat) / 549755813888), ((1460239217863 : Rat) / 1099511627776)⟩, ⟨((1556680861059 : Rat) / 1099511627776), ((1556680861061 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G003082F01AtU_exact : edge q11EdgeS004G003082F01U q11EdgeS004G003082Y = q11EdgeS004G003082F01 := by
  refine q11Edge082_exact q11EdgeS004G003082F01U q11EdgeS004G003082Y q11EdgeS004G003082F01LogArgument q11EdgeS004G003082F01AtanArgument q11EdgeS004G003082F01LogValue q11EdgeS004G003082F01AtanValue q11EdgeS004G003082F01
    q11EdgeS004G003082F01LogArgument_exact q11EdgeS004G003082F01AtanArgument_exact q11EdgeS004G003082F01LogValue_exact q11EdgeS004G003082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F01U = N3.frac (801464334796862146709) (214953574453150205000) := rfl
  have hBridge5 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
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
  have hInt17 : 0 < (214953574453150205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214953574453150204999 rfl
  have hInt18 : (0 : Int) * 214953574453150205000 ≤ (801464334796862146709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 801464334796862146709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082F01LogValue.lo = N3.frac (730119608931) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G003082F01LogValue.hi = N3.frac (1460239217863) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (730119608931 : Int) * (549755813888 : Int) = (730119608931 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.lo) = N3.frac (730119608931) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1460239217863 : Int) * (1099511627776 : Int) = (1460239217863 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.hi) = N3.frac (1460239217863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082F01AtanValue.lo = N3.frac (1556680861059) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G003082F01AtanValue.hi = N3.frac (1556680861061) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((730119608931 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (180363795043 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.lo) - (1 : Rat)) = N3.frac (180363795043) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (801464334796862146709 : Int) * (180363795043 : Int) * (118171977271626395475289047040000 : Int) = (144555149015575577268547072963487 : Int) * 214953574453150205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.lo) - (1 : Rat))) = N3.frac (144555149015575577268547072963487) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (1556680861059 : Int) * (369287428973832485860278272 : Int) = (304608908763194536784671875 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082F01AtanValue.lo) = N3.frac (304608908763194536784671875) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((144555149015575577268547072963487 : Int) * 369287428973832485860278272 + (304608908763194536784671875 : Int) * 118171977271626395475289047040000) * (118171977271626395475289047040000 : Int) = (242029999819797829039642072963487 : Int) * 118171977271626395475289047040000 * 369287428973832485860278272 := rfl
  have hBridge57 : ((q11EdgeS004G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F01AtanValue.lo)) = N3.frac (242029999819797829039642072963487) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1460239217863 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (360727590087 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.hi) - (1 : Rat)) = N3.frac (360727590087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (801464334796862146709 : Int) * (360727590087 : Int) * (236343954543252790950578094080000 : Int) = (289110298031952618871891008073683 : Int) * 214953574453150205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.hi) - (1 : Rat))) = N3.frac (289110298031952618871891008073683) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (1556680861061 : Int) * (369287428973832485860278272 : Int) = (304608908763585893698453125 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082F01AtanValue.hi) = N3.frac (304608908763585893698453125) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((289110298031952618871891008073683 : Int) * 369287428973832485860278272 + (304608908763585893698453125 : Int) * 236343954543252790950578094080000) * (236343954543252790950578094080000 : Int) = (484059999640647590838901008073683 : Int) * 236343954543252790950578094080000 * 369287428973832485860278272 := rfl
  have hBridge77 : ((q11EdgeS004G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F01AtanValue.hi)) = N3.frac (484059999640647590838901008073683) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (118171977271626395475289047040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2251928123880 : Int) * 118171977271626395475289047040000 ≤ (242029999819797829039642072963487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7267759653233874998284267814912 rfl
  have hInt80 : (242029999819797829039642072963487 : Int) * 1099511627776 < ((2251928123880 : Int)+1) * 118171977271626395475289047040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110904217618392520477004779225087 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F01AtanValue.lo))) = N3.frac (2251928123880) 1099511627776 := root129_rdn_cert (2251928123880 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (236343954543252790950578094080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2251928123885 : Int)-1) * 236343954543252790950578094080000 < (484059999640647590838901008073683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225772001970692403219666470699007 rfl
  have hInt84 : (484059999640647590838901008073683 : Int) * 1099511627776 ≤ (2251928123885 : Int) * 236343954543252790950578094080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10571952572560387730911623380992 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F01AtanValue.hi))) = N3.frac (2251928123885) 1099511627776 := root129_rup_cert (2251928123885 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082F01.g.lo = N3.frac (281491015485) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2251928123880 : Int) * 137438953472 = (281491015485 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F01AtanValue.lo))) = q11EdgeS004G003082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082F01.g.hi = N3.frac (2251928123885) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2251928123885 : Int) * 1099511627776 = (2251928123885 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F01AtanValue.hi))) = q11EdgeS004G003082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082F01.l.lo = N3.frac (730119608931) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (730119608931 : Int) * 549755813888 = (730119608931 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.lo) = q11EdgeS004G003082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082F01.l.hi = N3.frac (1460239217863) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1460239217863 : Int) * 1099511627776 = (1460239217863 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F01LogValue.hi) = q11EdgeS004G003082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082F01.a.lo = N3.frac (1556680861059) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1556680861059 : Int) * 1099511627776 = (1556680861059 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G003082F01AtanValue.lo = q11EdgeS004G003082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082F01.a.hi = N3.frac (1556680861061) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1556680861061 : Int) * 1099511627776 = (1556680861061 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G003082F01AtanValue.hi = q11EdgeS004G003082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082F01_exact : edge (q11EdgeS004G003082X + frequencyEdge 1) q11EdgeS004G003082Y = q11EdgeS004G003082F01 := by
  rw [q11EdgeS004G003082F01U_exact]
  exact q11EdgeS004G003082F01AtU_exact

end Li2Lean.P0.Q11Data
end
